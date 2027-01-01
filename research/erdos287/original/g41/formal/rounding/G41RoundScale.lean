import G41Chosen

/-! The working scale absorbs the row counts and the wheel cost. -/
noncomputable section
namespace Gap287.G41.Rounding
open Real Setup Length
set_option maxHeartbeats 1500000

variable (b : Forms) {M v : ℕ}
variable (big : Family.threshold (Family.exponent 4083 4079) ≤ M)
include big

theorem growth : 10^14 * (b.k:ℝ)^4 < V b M := by
  have v : 1 < V b M := by linarith only [half b big,b.logLarge big]
  exact Length.grow (Rate.logs b.size).2.2 v (workingLog b big)

theorem large : 10^10 < V b M := by
  have kp : (1:ℝ) ≤ b.k := by exact_mod_cast (show 1 ≤ b.k by have := b.kLower;omega)
  linarith only [growth b big,one_le_pow₀ (n := 4) kp]

theorem rowOverhead : (1+V b M)^b.k ≤ exp (0.001*V b M) := by
  have v := large b big
  have kp : (1:ℝ) ≤ b.k := by exact_mod_cast (show 1 ≤ b.k by have := b.kLower;omega)
  have vp : 0 < 1+V b M := by linarith
  have climb : (4000*(b.k:ℝ))^2 ≤ 1+V b M := by
    linarith only [growth b big,pow_le_pow_right₀ kp (by decide : 2 ≤ 4),sq_nonneg (b.k:ℝ)]
  have step := (le_sqrt (by positivity) vp.le).mpr climb
  have small : log (1+V b M) ≤ 2*√(1+V b M) := by
    have h := log_le_self (sqrt_nonneg (1+V b M))
    rw [log_sqrt vp.le] at h
    linarith only [h]
  rw [← log_le_iff_le_exp (pow_pos vp _),log_pow]
  linarith only [mul_le_mul_of_nonneg_left small (Nat.cast_nonneg b.k),
    mul_le_mul_of_nonneg_right step (sqrt_nonneg (1+V b M)),sq_sqrt vp.le,v]

theorem logWheel (s : Genuine b v) : log (b.W:ℝ) < 0.001*V b M := by
  have kp : (2:ℝ) ≤ b.k := by exact_mod_cast b.kLower
  have vp := logPower b big
  have bound : log (b.W:ℝ) < (2:ℝ)^((b.k:ℝ)^(1.6:ℝ)) := by
    rw [s.wheel]
    have a := b.kLower
    have two : 1 < b.k^(1000*b.k^3) := Nat.one_lt_pow (by positivity) a
    simpa only [one_mul] using fixedUpper b.size (by decide : 0 < 1) two v
  apply (bound.trans (absorbsF b big)).trans
  rw [← log_lt_log_iff (rpow_pos_of_pos vp _) (by positivity),
    log_rpow vp,log_mul (by norm_num) vp.ne',
    show (0.001:ℝ) = (1000:ℝ)⁻¹ by norm_num,log_inv]
  nlinarith only [workingLog b big,kp,log_le_self (by norm_num : (0:ℝ) ≤ 1000)]

theorem lowerMass (s : Genuine b v) : exp (0.998*V b M) ≤ Length.mass b M := by
  have x := endpoint b (show 0 < M by have := Forms.large big;omega)
  have w : (0:ℝ) < b.W := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt s.interval.2)
  rw [Length.mass,← log_le_log_iff (exp_pos _) (by positivity),log_exp,
    log_div (by positivity) w.ne',log_mul (by norm_num) x.ne',
    show (0.002:ℝ) = (500:ℝ)⁻¹ by norm_num,log_inv]
  change _ ≤ -log 500 + V b M - log b.W
  linarith only [large b big,logWheel b big s,log_le_self (by norm_num : (0:ℝ) ≤ 500)]

theorem tiny : exp (-0.01*V b M) ≤ 1/(10^12*(b.k:ℝ)^2) := by
  have kp : (2:ℝ) ≤ b.k := by exact_mod_cast b.kLower
  rw [← log_le_log_iff (exp_pos _) (by positivity),log_exp,
    log_div (by norm_num) (by positivity),log_one,log_mul (by norm_num) (by positivity),
    log_pow,log_pow]
  push_cast
  linarith only [large b big,b.kLog,log_le_self (by norm_num : (0:ℝ) ≤ 10)]

#print axioms growth
#print axioms large
#print axioms rowOverhead
#print axioms logWheel
#print axioms lowerMass
#print axioms tiny
end Gap287.G41.Rounding
