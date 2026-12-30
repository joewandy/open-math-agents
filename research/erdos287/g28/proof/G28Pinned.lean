import G28Repair

/-! An exact lower bound with the reciprocal mass of a required subset
charged before the remaining sites. This applies even with no row tests. -/
namespace Gap287.G28
open Finset Real
variable {S F : Finset ℕ} {m M : ℕ}

theorem charged (pos : 0 < m) (bounds : ∀ n ∈ S, m ≤ n ∧ n ≤ M)
    (one : ∑ n ∈ S, 1 / (n : ℝ) = 1)
    (fixed : F ⊆ S) (rest : (S \ F).Nonempty) :
    (M:ℝ)+1 ≤ exp (2 * (1 - ∑ n ∈ F, 1 / (n : ℝ))) *
      (↑(m + #(holes S m M) + 2 * #F : ℕ) : ℝ) := by
  have h := displaced_cost pos rest (fun n hn => bounds n (mem_sdiff.mp hn).1)
  have unit := sum_sdiff (f := fun n : ℕ => 1/(n:ℝ)) fixed
  rw [one] at unit
  rw [eq_sub_of_add_eq unit] at h
  have cost : #(S \ (S \ F)) ≤ #F := by
    apply card_le_card
    intro i hi
    obtain ⟨a,b⟩ := mem_sdiff.mp hi
    by_contra no
    exact b (mem_sdiff.mpr ⟨a,no⟩)
  have loss := loss_of_erase (show m ≤ m+0 from le_rfl) cost (M := M)
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  exact_mod_cast (show m + #(holes (S \ F) m M) ≤ m + #(holes S m M) + 2 * #F by omega)

theorem fixed_start (pos : 0 < m) (lt : m < M) (start : m ∈ S) (last : M ∈ S)
    (bounds : ∀ n ∈ S, m ≤ n ∧ n ≤ M) (one : ∑ n ∈ S, 1 / (n : ℝ) = 1) :
    (M:ℝ)+1 ≤ exp (2 - 2/(m:ℝ)) * (↑(m + #(holes S m M) + 2 : ℕ) : ℝ) := by
  have rest : (S \ {m}).Nonempty := ⟨M,mem_sdiff.mpr ⟨last,by simpa using lt.ne'⟩⟩
  simpa only [sum_singleton,card_singleton,mul_sub,mul_one,← mul_div_assoc]
    using charged pos bounds one (singleton_subset_iff.mpr start) rest

theorem starts_at_two (lt : 2 < M) (start : 2 ∈ S) (last : M ∈ S)
    (bounds : ∀ n ∈ S, 2 ≤ n ∧ n ≤ M) (one : ∑ n ∈ S, 1 / (n : ℝ) = 1) :
    (M:ℝ)+1 ≤ exp 1 * (#(holes S 2 M) + 4 : ℝ) := by
  have h := fixed_start (by decide : 0 < 2) lt start last bounds one
  push_cast at h
  norm_num at h
  convert h using 2
  ring

#print axioms charged
#print axioms fixed_start
#print axioms starts_at_two
end Gap287.G28
