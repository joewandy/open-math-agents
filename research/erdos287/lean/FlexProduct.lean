import FlexChord
import FourierInversion
import OddInteger

/-!
Every index may have a different multiplier. Neither the multipliers
nor the surviving index set need to be specified before the prime.
Each index occurs once, and repeated values are allowed.
-/

noncomputable section
namespace Gap287.G23.Flex

open Finset Real Rect OddSupport
open scoped Classical

variable {ι : Type*} {p D : ℕ} {α : ℝ} {C S : Finset ι} {f g : ι → ZMod p}

/-- Each chosen summand maps to the original summand by a bounded
integer multiple, at the same frequency. -/
def Related (D : ℕ) (C : Finset ι) (g f : ι → ZMod p) : Prop :=
  ∀ j ∈ C, ∃ m : ℕ, m ≤ D ∧ (m:ZMod p) * g j = f j

theorem Related.restrict (rel : Related D C g f) (sub : S ⊆ C) : Related D S g f :=
  fun j hj => rel j (sub hj)

theorem reciprocal [Fact p.Prime] (i H : ι → ℕ)
    (choose : ∀ j ∈ C, i j ≤ D ∧ ¬p ∣ i j) :
    Related D C (fun j => invMod p (i j * H j)) (fun j => invMod p (H j)) := by
  intro j hj
  obtain ⟨bound,unit⟩ := choose j hj
  refine ⟨i j,bound,?_⟩
  have nz : (i j:ZMod p) ≠ 0 := by rw [Ne,ZMod.natCast_eq_zero_iff]; exact unit
  change (i j:ZMod p) * ((i j*H j:ℕ):ZMod p)⁻¹ = (H j:ZMod p)⁻¹
  rw [Nat.cast_mul,mul_inv,← mul_assoc,mul_inv_cancel₀ nz,one_mul]

variable [NeZero p]

/-- Characteristic function of the independent Bernoulli(α) subset sum. -/
def transform (α : ℝ) (C : Finset ι) (f : ι → ZMod p) (h : ZMod p) :=
  ∏ j ∈ C, factor α (ZMod.stdAddChar (h * f j))

theorem character_compare (bias : Bias α D) {m : ℕ} (cap : m ≤ D) (z : ZMod p) :
    ‖(1+ZMod.stdAddChar z)/2‖ ≤ ‖factor α (ZMod.stdAddChar ((m:ZMod p)*z))‖ := by
  rw [← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
  exact factor_compare bias cap (by rw [ZMod.stdAddChar_apply,Circle.norm_coe])

theorem product_compare (bias : Bias α D) (rel : Related D C g f) (t h : ZMod p) :
    ‖mode C g t h‖ ≤ ‖transform α C f h‖ := by
  have one : ‖ZMod.stdAddChar (h*(-t))‖ = 1 := by rw [ZMod.stdAddChar_apply,Circle.norm_coe]
  rw [mode,norm_mul,one,one_mul,norm_prod,transform,norm_prod]
  refine prod_le_prod (fun _ _ => norm_nonneg _) fun j hj => ?_
  obtain ⟨m,cap,eq⟩ := rel j hj
  rw [← eq,mul_left_comm h (m:ZMod p)]
  exact character_compare bias cap _

theorem product_inverse [Fact p.Prime] (bias : Bias α D) (i H : ι → ℕ)
    (choose : ∀ j ∈ C, i j ≤ D ∧ ¬p ∣ i j) (t h : ZMod p) :
    ‖mode C (fun j => ((i j * H j : ℕ) : ZMod p)⁻¹) t h‖ ≤
    ‖transform α C (fun j => (H j:ZMod p)⁻¹) h‖ :=
  product_compare bias (reciprocal i H choose) t h

/-- The estimate is pointwise, so any subset of the frequencies is allowed. -/
theorem square_compare (bias : Bias α D) (rel : Related D C g f)
    (F : Finset (ZMod p)) (t : ZMod p) :
    ∑ h ∈ F, ‖mode C g t h‖^2 ≤ ∑ h : ZMod p, ‖transform α C f h‖^2 := by
  exact le_trans (sum_le_sum (fun h _ =>
    pow_le_pow_left₀ (norm_nonneg _) (product_compare bias rel t h) 2))
      (sum_le_sum_of_subset_of_nonneg (subset_univ F) fun _ _ _ => sq_nonneg _)

#print axioms Related.restrict
#print axioms reciprocal
#print axioms character_compare
#print axioms product_compare
#print axioms product_inverse
#print axioms square_compare
end Gap287.G23.Flex
end
