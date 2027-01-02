import PairProduct

/-! Three separate normalizations of the same ordered sum. -/
noncomputable section
namespace Gap287.G41.Direct.Pair
open Finset Moment Credit Signed
open scoped Classical
set_option maxHeartbeats 3000000

def Target (b : Sample) (F : ℕ → ℝ) := 11 * W b F ≤ 1.078 * (mass b F)^2
def RateGoal (b : Sample) (F : ℕ → ℝ) (T : ℝ) := 11 * W b F ≤ 6.44 * T^2

variable {b : Sample} {A F : ℕ → ℝ} {T : ℝ}

/-- This direction uses the mass ceiling and the upper estimate on H. -/
theorem rate_of_target (hp : 0 ≤ mass b F) (cap : mass b F ≤ 2.444032 * primeMass b)
    (upper : primeMass b ≤ 1.00001 * T) (h : Target b F) : RateGoal b F T := by
  have m : mass b F ≤ 2.444032 * 1.00001 * T := by linarith only [cap, upper]
  have s := pow_le_pow_left₀ hp m 2
  unfold Target at h
  unfold RateGoal
  linarith only [h, s, sq_nonneg T]

/-- The sufficient bound in the reverse direction is smaller than 6.44. -/
theorem target_from_floor (low : 0 ≤ T) (hit : 0.99999 * T ≤ primeMass b)
    (floor : 2.44073 * primeMass b ≤ mass b F)
    (cost : 11 * W b F ≤ 6.42169 * T^2) : Target b F := by
  have m : 2.44073 * 0.99999 * T ≤ mass b F := by linarith only [floor, hit]
  have s := pow_le_pow_left₀ (by positivity) m 2
  unfold Target
  linarith only [cost, s, sq_nonneg T]

/-- An algebraic control on normalization. Even scalar values within
the stated mass intervals can satisfy 6.44 while failing 1.078. This
is not a sample of integers. Here the values are divided by T or T². -/
theorem different_costs :
    0.99999 ≤ (1:ℝ) ∧ (1:ℝ) ≤ 1.00001 ∧
    (2.44073:ℝ)*1 ≤ 2.442 ∧ (2.442:ℝ) ≤ 2.444032*1 ∧
    (6.435:ℝ) ≤ 6.44 ∧ (1.078:ℝ)*2.442^2 < 6.435 := by norm_num

theorem second_of_rate (high : T ≤ 35.0834264) (low : 0 ≤ T)
    (hit : 0.99999 * T ≤ primeMass b)
    (d : diagonal b F ≤ 1.89512 * primeMass b) (h : RateGoal b F T) :
    U₂ b F ≤ 22.445 * primeMass b := by
  have s := mul_le_mul_of_nonneg_left high low
  rw [second]
  unfold RateGoal at h
  linarith only [s, low, hit, d, h]

theorem separate_rate (w : Signed.Test A F) (e : Estimates b A T)
    (p : Projection b T) (floor : 2.44073 * primeMass b ≤ mass b F)
    (d : diagonal b F ≤ 1.89512 * primeMass b) (h : RateGoal b F T) :
    Separated b :=
  restricted_U₂ w e p floor (second_of_rate e.high (by linarith only [e.low]) e.hit d h)

theorem separate_target (w : Signed.Test A F) (e : Estimates b A T)
    (p : Projection b T) (floor : 2.44073 * primeMass b ≤ mass b F)
    (cap : mass b F ≤ 2.444032 * primeMass b)
    (upper : primeMass b ≤ 1.00001 * T)
    (d : diagonal b F ≤ 1.89512 * primeMass b) (h : Target b F) :
    Separated b :=
  separate_rate w e p floor d
    (rate_of_target (by linarith only [floor, e.low, e.hit]) cap upper h)

#print axioms rate_of_target
#print axioms target_from_floor
#print axioms different_costs
#print axioms second_of_rate
#print axioms separate_rate
#print axioms separate_target
end Gap287.G41.Direct.Pair
