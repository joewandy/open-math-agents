import G41ClassicalReturn
import Mathlib.Algebra.Order.Chebyshev

/-! First Cauchy estimate, allowing arbitrary outer phases and weights
depending on the one class. Signs may be handled separately before the square. -/
noncomputable section
namespace Gap287.G41.Smooth
open Finset Erdos287 Erdos287.PairPrimeMoment Gap287.Signed
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
attribute [local irreducible] DICutoff.order

variable {R H : Finset ℕ} {A : ℤ} {r h : ℕ} {K M N ε X U D C F : ℝ} {J : Type}
  {u : ℕ+} {S : Finset Cell}

def first (R H : Finset ℕ) (A : ℤ) (u : ℕ+) (S : Finset Cell) (label : Row → J)
    (a : Row → ℂ) (z : Cell → J → ℂ) : ℂ :=
  ∑ p ∈ S, ∑ t ∈ R ×ˢ H, z p (label t) * (a t * phase A u p t)

theorem first_eq [Fintype J] (R H : Finset ℕ) (A : ℤ) (u : ℕ+) (S : Finset Cell)
    (label : Row → J) (a : Row → ℂ) (z : Cell → J → ℂ) :
    first R H A u S label a z =
      ∑ p ∈ S ×ˢ (univ : Finset J), z p.1 p.2 * row R H A u label a p.1 p.2 := by
  rw [first,sum_product]
  apply sum_congr rfl
  intro p _
  simp only [row,mul_sum]
  rw [sum_comm (s := (univ : Finset J))]
  apply sum_congr rfl
  intro t _
  rw [sum_eq_single_of_mem (label t) (mem_univ _)]
  · simp
  intro i _ hi
  simp [hi]

theorem first_cauchy [Fintype J] (R H : Finset ℕ) (A : ℤ) (u : ℕ+) (S : Finset Cell)
    (label : Row → J) (a : Row → ℂ) (z : Cell → J → ℂ) :
    ‖first R H A u S label a z‖ ^ 2 ≤
      (∑ p ∈ S, ∑ j : J, ‖z p j‖ ^ 2) * (∑ p ∈ S, ∑ j : J, ‖row R H A u label a p j‖ ^ 2) := by
  rw [first_eq]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  simp only [norm_mul]
  simpa only [sum_product] using sum_mul_sq_le_sq_mul_sq (S ×ˢ (univ : Finset J))
    (fun p => ‖z p.1 p.2‖) (fun p => ‖row R H A u label a p.1 p.2‖)

theorem first_bound [Fintype J] (b : Box R H A r h K)
    (label : Row → J) (a : Row → ℂ) (z : Cell → J → ℂ)
    (ha : ∀ t ∈ R ×ˢ H, ‖a t‖ ≤ M)
    (hu : u ∈ posWin U) (g : Guard r h A ε X U D C F) (inside : Inside D C S) :
    ‖first R H A u S label a z‖ ^ 2 ≤
      (∑ p ∈ S, ∑ j : J, ‖z p j‖ ^ 2) * totalCost r h A K M ε X U D C F :=
  (first_cauchy _ _ _ _ _ _ _ _).trans
    (mul_le_mul_of_nonneg_left (square_bound b label a ha hu g inside)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _))

theorem first_uniform [Fintype J] (b : Box R H A r h K)
    (label : Row → J) (a : Row → ℂ) (z : Cell → J → ℂ)
    (ha : ∀ t ∈ R ×ˢ H, ‖a t‖ ≤ M) (hz : ∀ p ∈ S, ∀ j, ‖z p j‖ ≤ N)
    (hu : u ∈ posWin U) (g : Guard r h A ε X U D C F) (inside : Inside D C S) :
    ‖first R H A u S label a z‖ ^ 2 ≤
      S.card * (Fintype.card J:ℝ) * N^2 * totalCost r h A K M ε X U D C F := by
  have m : (∑ p ∈ S, ∑ j : J, ‖z p j‖ ^ 2) ≤ S.card * (Fintype.card J:ℝ) * N^2 := by
    calc
      _ ≤ ∑ _p ∈ S, ∑ _j : J, N^2 :=
        sum_le_sum fun p hp => sum_le_sum fun j _ =>
          pow_le_pow_left₀ (norm_nonneg _) (hz p hp j) 2
      _ = _ := by rw [sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul,mul_assoc]
  exact (first_cauchy _ _ _ _ _ _ _ _).trans (mul_le_mul m
    (square_bound b label a ha hu g inside) (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      sq_nonneg _) (by positivity))

def quotient (Q : ℕ) (t : Row) : ZMod Q := t.2 * (t.1 : ZMod Q)⁻¹

theorem quotient_eq (Q : ℕ) (t : Row) (hr : t.1.Coprime Q) :
    quotient Q t * (t.1 : ZMod Q) = (t.2 : ZMod Q) := by
  rw [quotient,mul_assoc,ZMod.inv_mul_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr hr),mul_one]

/-- h need not be coprime to Q. In particular j = 0 is retained. -/
theorem quotient_bound {Q : ℕ} [NeZero Q] (b : Box R H A r h K)
    (a : Row → ℂ) (z : Cell → ZMod Q → ℂ)
    (ha : ∀ t ∈ R ×ˢ H, ‖a t‖ ≤ M) (hz : ∀ p ∈ S, ∀ j, ‖z p j‖ ≤ N)
    (hu : u ∈ posWin U) (g : Guard r h A ε X U D C F) (inside : Inside D C S) :
    ‖first R H A u S (quotient Q) a z‖ ^ 2 ≤
      S.card * (Q:ℝ) * N^2 * totalCost r h A K M ε X U D C F := by
  simpa only [ZMod.card] using first_uniform b (quotient Q) a z ha hz hu g inside

#print axioms first_eq
#print axioms first_cauchy
#print axioms first_bound
#print axioms first_uniform
#print axioms quotient_eq
#print axioms quotient_bound
end Gap287.G41.Smooth
end
