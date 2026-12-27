import FlexChord

/-!
Probability of each subset, total mass and probability that two
independent draws select the same subset. All identities are finite.
-/

noncomputable section
namespace Gap287.G23.Flex

open Finset Real
open scoped Classical

variable {ι : Type*} {α : ℝ} {C S V : Finset ι}

def weight (α : ℝ) (C V : Finset ι) : ℝ := α^#V * (1-α)^(#C-#V)

def diagonal (α : ℝ) (n : ℕ) := (α^2+(1-α)^2)^n

theorem weight_nonneg (lo : 0 ≤ α) (hi : α ≤ 1) (C V : Finset ι) :
    0 ≤ weight α C V := by
  have := sub_nonneg.mpr hi
  unfold weight
  positivity

theorem subset_binomial (C : Finset ι) (u v : ℝ) :
    ∑ V ∈ C.powerset, u^#V * v^(#C-#V) = (u+v)^#C := by
  rw [← prod_const,prod_add (fun _ => u) (fun _ => v)]
  refine sum_congr rfl fun V hv => ?_
  rw [prod_const,prod_const,card_sdiff_of_subset (mem_powerset.mp hv)]

theorem weight_total (C : Finset ι) (α : ℝ) :
    ∑ V ∈ C.powerset, weight α C V = 1 := by
  rw [show (∑ V ∈ C.powerset, weight α C V) = (α + (1-α))^#C from
    subset_binomial C _ _,add_sub_cancel,one_pow]

theorem diagonal_exact (C : Finset ι) (α : ℝ) :
    ∑ V ∈ C.powerset, weight α C V ^2 = diagonal α #C := by
  rw [diagonal,← subset_binomial]
  refine sum_congr rfl fun V _ => ?_
  rw [weight,mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul,
    Nat.mul_comm #V 2,Nat.mul_comm (#C-#V) 2]

theorem diagonal_bound (C : Finset ι) (lo : 0 ≤ α) (hi : α ≤ 1/2) :
    diagonal α #C ≤ exp (-(#C:ℝ)*α) := by
  have cmp : α^2+(1-α)^2 ≤ exp (-α) := by
    linarith only [mul_le_mul_of_nonneg_left hi lo, add_one_le_exp (-α)]
  rw [show -(#C:ℝ)*α = #C*(-α) by ring,exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) cmp _

/-- The probability of a surviving subset in the original draw includes
the independent event that the omitted bits are zero. -/
theorem weight_restrict (α : ℝ) (sub : S ⊆ C) (hv : V ⊆ S) :
    weight α S V * (1-α)^(#C-#S) = weight α C V := by
  have vs := card_le_card hv
  have sc := card_le_card sub
  rw [weight,weight,mul_assoc,← pow_add,show #S-#V+(#C-#S)=#C-#V by omega]

#print axioms weight_nonneg
#print axioms subset_binomial
#print axioms weight_total
#print axioms diagonal_exact
#print axioms diagonal_bound
#print axioms weight_restrict
end Gap287.G23.Flex
end
