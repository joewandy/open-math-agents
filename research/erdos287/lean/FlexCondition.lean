import FlexCollision

/-!
Deleting indices means conditioning all missing Bernoulli bits to be
zero. Use two independent copies to control the full squared Fourier sum.
-/

noncomputable section
namespace Gap287.G23.Flex

open Finset Real Rect OddSupport
open scoped Classical

variable {ι : Type*} {p D : ℕ} {α : ℝ} {C S V W : Finset ι} {f g : ι → ZMod p}

theorem pair_nonneg (lo : 0 ≤ α) (hi : α ≤ 1) (C : Finset ι) (f : ι → ZMod p)
    (V W : Finset ι) : 0 ≤ pairMass α C f V W := by
  unfold pairMass
  split
  · exact mul_nonneg (weight_nonneg lo hi C V) (weight_nonneg lo hi C W)
  · exact le_rfl

theorem score_nonnegative (lo : 0 ≤ α) (hi : α ≤ 1) (C : Finset ι) (f : ι → ZMod p) :
    0 ≤ biasedScore α C f :=
  mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    pair_nonneg lo hi _ _ _ _)

theorem restrict_pair (α : ℝ) (sub : S ⊆ C) (hv : V ⊆ S) (hw : W ⊆ S)
    (f : ι → ZMod p) :
    pairMass α S f V W * ((1-α)^(#C-#S))^2 = pairMass α C f V W := by
  unfold pairMass
  split
  · rw [← weight_restrict α sub hv,← weight_restrict α sub hw]
    ring
  · rw [zero_mul]

theorem restrict_score (lo : 0 ≤ α) (hi : α ≤ 1) (sub : S ⊆ C) (f : ι → ZMod p) :
    biasedScore α S f * ((1-α)^(#C-#S))^2 ≤ biasedScore α C f := by
  have sub' : S.powerset ⊆ C.powerset :=
    fun _ hv => mem_powerset.mpr ((mem_powerset.mp hv).trans sub)
  have nn := pair_nonneg lo hi C f
  rw [biasedScore,biasedScore,mul_assoc,Finset.sum_mul]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  calc
    _ = ∑ V ∈ S.powerset, ∑ W ∈ S.powerset, pairMass α C f V W := by
      refine sum_congr rfl fun V hv => ?_
      rw [Finset.sum_mul]
      exact sum_congr rfl fun W hw =>
        restrict_pair α sub (mem_powerset.mp hv) (mem_powerset.mp hw) f
    _ ≤ ∑ V ∈ S.powerset, ∑ W ∈ C.powerset, pairMass α C f V W :=
      sum_le_sum fun V _ => sum_le_sum_of_subset_of_nonneg sub' fun W _ _ => nn V W
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub' fun V _ _ => sum_nonneg fun W _ => nn V W

/-- Pairwise collision cost of erasing d bits. -/
theorem missing_mass (lo : 0 ≤ α) (half : α ≤ 1/2) (d : ℕ) :
    exp (-4*α*d) ≤ ((1-α)^d)^2 := by
  have unit : exp (-(2*α)) ≤ 1-α := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith only [mul_le_mul_of_nonneg_left half lo,
      mul_le_mul_of_nonneg_right (add_one_le_exp (2*α)) (show 0 ≤ 1-α by linarith)]
  have pair := pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (exp_pos _).le unit d) 2
  rw [← exp_nat_mul,← exp_nat_mul] at pair
  refine le_trans (exp_le_exp.mpr ?_) pair
  push_cast
  exact le_of_eq (by ring)

theorem loss_bound (lo : 0 ≤ α) (half : α ≤ 1/2) (sub : S ⊆ C)
    (f : ι → ZMod p) :
    biasedScore α S f ≤ biasedScore α C f * exp (4*α*(#C-#S:ℕ)) := by
  have hi : α ≤ 1 := by linarith
  have h := (mul_le_mul_of_nonneg_left (missing_mass lo half (#C-#S))
    (score_nonnegative lo hi S f)).trans (restrict_score lo hi sub f)
  rw [show -4*α*((#C-#S:ℕ):ℝ) = -(4*α*((#C-#S:ℕ):ℝ)) by ring,exp_neg,← div_eq_mul_inv] at h
  exact (div_le_iff₀ (exp_pos _)).mp h

#print axioms pair_nonneg
#print axioms score_nonnegative
#print axioms restrict_pair
#print axioms restrict_score
#print axioms missing_mass
#print axioms loss_bound
end Gap287.G23.Flex
end
