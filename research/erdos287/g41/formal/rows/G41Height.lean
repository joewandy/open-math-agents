import G41Scale

/-! Verify the working scale with V = log (SM/D), including the
exponents used by the character and spectral estimates. -/
noncomputable section
namespace Gap287.G41.Setup
open Real Finset Length
set_option maxHeartbeats 1700000

variable (b : Forms) {M i : ℕ}

theorem exponentLog (R : ℕ) (h : Family.threshold R ≤ M) :
    (2:ℝ)^R * log 2 ≤ log (M:ℝ) := by
  have a : (2:ℝ)^(2^R : ℕ) ≤ M := by
    unfold Family.threshold at h
    exact_mod_cast h
  have u := log_le_log (by positivity) a
  rw [log_pow] at u
  push_cast at u
  exact u

variable (big : Family.threshold (Family.exponent 4083 4079) ≤ M)
include big

theorem towerV : (2:ℝ)^(9000*4083*b.k^2 : ℕ) < V b M := by
  have q := exponentLog _ big
  have eq : Family.exponent 4083 4079 = 10000*4083*b.k^2 := by rw [b.size];rfl
  rw [eq] at q
  have kp : 1 ≤ b.k^2 := one_le_pow₀ (by have := b.kLower;omega)
  have l := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show 9000*4083*b.k^2+2 ≤ 10000*4083*b.k^2 by omega)
  rw [pow_add] at l
  have h := mul_le_mul_of_nonneg_right l (show 0 ≤ log 2 by linarith only [log_two_gt_d9])
  have d := mul_le_mul_of_nonneg_right log_two_gt_d9.le
    (show (0:ℝ) ≤ 2^(9000*4083*b.k^2 : ℕ) by positivity)
  linarith only [q,h,d,half b big,show (0:ℝ) ≤ 2^(9000*4083*b.k^2 : ℕ) by positivity]

theorem workingLog : 6000*4083*(b.k:ℝ)^2 < log (V b M) := by
  have step := log_lt_log (by positivity) (towerV b big)
  rw [log_pow] at step
  push_cast at step
  linarith only [step,mul_le_mul_of_nonneg_left log_two_gt_d9.le (sq_nonneg (b.k:ℝ)),
    sq_nonneg (b.k:ℝ)]

theorem workingCoeff (hi : i ∈ range b.k) : (b.c i:ℝ) < V b M ^ (1/8:ℝ) := by
  have kp : (0:ℝ) < b.k := by exact_mod_cast (show 0 < b.k by have := b.kLower;omega)
  have cp : (0:ℝ) < b.c i := Nat.cast_pos.mpr (b.cp i hi)
  have vp := logPower b big
  have h := log_lt_log cp
    (show (b.c i:ℝ) < (b.k:ℝ)^(1000*b.k^2 : ℕ) by exact_mod_cast b.cb i hi)
  rw [log_pow] at h
  push_cast at h
  rw [← log_lt_log_iff cp (rpow_pos_of_pos vp _),log_rpow vp]
  linarith only [h,mul_lt_mul_of_pos_left b.kLog (pow_pos kp 2),workingLog b big,sq_nonneg (b.k:ℝ)]

theorem workingD : log (10*(b.D:ℝ)) < V b M ^ (0.005:ℝ) := by
  have kp : (2:ℝ) ≤ b.k := by exact_mod_cast b.kLower
  have vp := logPower b big
  apply (bigD b).trans_lt
  rw [← log_lt_log_iff (by positivity) (rpow_pos_of_pos vp _),
    log_mul (by norm_num) (by positivity),log_pow,log_pow,log_rpow vp]
  push_cast
  nlinarith only [kp, workingLog b big,b.kLog,log_le_self (by norm_num : (0:ℝ) ≤ 10)]

#print axioms exponentLog
#print axioms towerV
#print axioms workingLog
#print axioms workingCoeff
#print axioms workingD
end Gap287.G41.Setup
