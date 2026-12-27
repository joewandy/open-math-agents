import FiveDilation

/-! Discard dilations having more than one hundred factors from the support. -/

noncomputable section
namespace Gap287.G23.Five
open Finset FiveCenters
open scoped Classical

namespace Level

def factors (P : Finset ℕ) (n : ℕ) := P.filter (fun q => q ∣ n)

def usable (g : Level) (P : Finset ℕ) :=
  g.allowed.filter (fun l => #(factors P l) ≤ 100)

def columns (P : Finset ℕ) :=
  P ∪ (P ×ˢ P).image (fun t => t.1*t.2)

/-- Only the support, its lower cutoff and its total reciprocal mass
enter into the multiplicity argument. -/
structure Support (g : Level) (C : Finset Cell) (P : Finset ℕ) : Prop where
  prime : ∀ q ∈ P, Nat.Prime q
  high : ∀ q ∈ P, g.M < q
  mass : (∑ q ∈ P, 1/(q:ℝ)) ≤ 0.2
  shape : ∀ j ∈ C, j.1 ∈ P ∧ j.2 ∈ columns P

theorem transpose (A B : Finset ℕ) (R : ℕ → ℕ → Prop) [∀ a b, Decidable (R a b)] :
    (∑ a ∈ A, (#(B.filter (R a)):ℝ)) = ∑ b ∈ B, (#(A.filter (fun a => R a b)):ℝ) := by
  have h (U : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] :
      (#(U.filter p):ℝ) = ∑ j ∈ U, if p j then (1:ℝ) else 0 := by
    rw [← sum_filter]
    simp
  simp_rw [h]
  exact sum_comm

variable {g : Level} {C : Finset Cell} {P D : Finset ℕ} {q : ℕ}

theorem multiples (sub : D ⊆ g.allowed) (pos : 0 < q) :
    (#(divisible D q):ℝ) ≤ g.X*(1/(q:ℝ)) := by
  have range (l : ℕ) (hl : l ∈ D) : (0:ℝ) < l ∧ (l:ℝ) ≤ g.X :=
    ⟨Nat.cast_pos.mpr (g.eligible l (sub hl)).pos,(g.eligible l (sub hl)).high⟩
  have bound := quotient_count pos le_rfl g.X_pos.le range
  rw [zero_div,band,Nat.card_Ioc,Nat.floor_zero,Nat.sub_zero] at bound
  rw [← mul_div_assoc,mul_one]
  exact (Nat.cast_le.mpr bound).trans (Nat.floor_le (div_nonneg g.X_pos.le (Nat.cast_nonneg _)))

theorem Support.total (s : g.Support C P) (sub : D ⊆ g.allowed) :
    (∑ l ∈ D, (#(factors P l):ℝ)) ≤ 0.2*g.X := by
  calc
    _ = ∑ q ∈ P, (#(divisible D q):ℝ) := transpose D P (fun l q => q ∣ l)
    _ ≤ ∑ q ∈ P, g.X*(1/(q:ℝ)) := sum_le_sum fun q hq => multiples sub (s.prime q hq).pos
    _ = g.X*(∑ q ∈ P, 1/(q:ℝ)) := (mul_sum ..).symm
    _ ≤ _ := by rw [mul_comm 0.2]; exact mul_le_mul_of_nonneg_left s.mass g.X_pos.le

theorem Support.count (s : g.Support C P) : 0.01*g.X < #(g.usable P) := by
  let D := g.allowed \ g.usable P
  have sub : g.usable P ⊆ g.allowed := filter_subset _ _
  have bound : 100*(#D:ℝ) ≤ ∑ l ∈ D, (#(factors P l):ℝ) := by
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro l hl
    obtain ⟨a,b⟩ := mem_sdiff.mp hl
    have gt : 100 < #(factors P l) :=
      lt_of_not_ge (fun le => b (mem_filter.mpr ⟨a,le⟩))
    exact_mod_cast gt.le
  have total := bound.trans (s.total (show D ⊆ g.allowed from sdiff_subset))
  have eq : (#D:ℝ) + #(g.usable P) = #(g.allowed) := by
    exact_mod_cast card_sdiff_add_card_eq_card sub
  linarith only [total,g.allowed_count,eq]

end Level

end Gap287.G23.Five
end
