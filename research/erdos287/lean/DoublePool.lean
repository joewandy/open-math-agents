import PoolCandidates

/-! Explicit consecutive multipliers and an exact count of distinct
arithmetic choices. Primality is not a condition of this count. -/
namespace Gap287.G23.DoublePool
open Finset

def start (Y u : ℕ) := first Y u (H u)

def pool (Y u : ℕ) := (window Y u (H u)).image (candidate u)

variable {Y u k : ℕ}

theorem start_pos (Y u : ℕ) : 1 ≤ start Y u := first_pos _ _ _

theorem long_run (hu : 40 ≤ u) (lo : 2^(18*u) ≤ Y) (hi : Y < 2^(18*(u+1)))
    (beginning : start Y u ≤ k) (ending : k < start Y u + width u) :
    Good Y u (candidate u k) := by
  exact window_good hu lo hi
    (run (by omega) (scale_gap lo) (step_pos _) ((room hu).trans lo)
      (mem_Ico.mpr ⟨beginning,ending⟩))

theorem consecutive (hu : 100 ≤ u) (lo : 2^(18*u) ≤ Y) (hi : Y < 2^(18*(u+1))) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k → k < k₀ + 2^(u/4) →
      let p := 1 + k*(Nat.lcmUpto u * 2^(13*u/2))
      Y ≤ u*p^2 ∧ 10*u*p^2 ≤ 11*Y ∧ 2^(3*(2*u+4)) < p ∧ p < 2^(2*(13*u/2)) := by
  refine ⟨start Y u, start_pos _ _, ?_⟩
  intro k left right
  have big : 40 ≤ u := by omega
  have good := long_run big lo hi left (right.trans_le (Nat.add_le_add_left (width_le big) _))
  exact ⟨good.lower,good.upper,good.big,good.small⟩

theorem pool_card (Y u : ℕ) : #(pool Y u) =
    first (11*Y+1) (10*u) (H u) - start Y u := by
  rw [pool,card_image_of_injective _ (candidate_strict u).injective,window,Nat.card_Ico]
  rfl

theorem pool_count (hu : 40 ≤ u) (lo : 2^(18*u) ≤ Y) : width u ≤ #(pool Y u) := by
  rw [pool,card_image_of_injective _ (candidate_strict u).injective]
  exact count (by omega) (scale_gap lo) (step_pos u) ((room hu).trans lo)

theorem pool_iff (hu : 40 ≤ u) (lo : 2^(18*u) ≤ Y) (hi : Y < 2^(18*(u+1))) (p : ℕ) :
    p ∈ pool Y u ↔ (∃ k : ℕ, p = candidate u k) ∧ Good Y u p := by
  rw [pool,mem_image]
  constructor
  · rintro ⟨k,hk,rfl⟩
    exact ⟨⟨k,rfl⟩,window_good hu lo hi hk⟩
  · rintro ⟨⟨k,rfl⟩,good⟩
    exact ⟨k,(good_iff hu lo hi).mp good,rfl⟩

theorem width_750 : width 750 = 2^365 := by
  have log : Nat.log 2 750 = 9 := by decide
  rw [width,exponent,log]

theorem choose_scale (min : 2^(18*40) ≤ Y) :
    let u := Nat.log 2 Y / 18
    40 ≤ u ∧ 2^(18*u) ≤ Y ∧ Y < 2^(18*(u+1)) := by
  have nz : Y ≠ 0 := (lt_of_lt_of_le (by positivity) min).ne'
  have log := Nat.le_log_of_pow_le (by decide : 1 < 2) min
  dsimp only
  refine ⟨by omega,?_,?_⟩
  · exact (Nat.pow_le_pow_right (by decide) (Nat.mul_div_le _ _)).trans
      (Nat.pow_log_le_self _ nz)
  · exact (Nat.lt_pow_succ_log_self (by decide) Y).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))

#print axioms start_pos
#print axioms long_run
#print axioms consecutive
#print axioms pool_card
#print axioms pool_count
#print axioms pool_iff
#print axioms width_750
#print axioms choose_scale
end Gap287.G23.DoublePool
