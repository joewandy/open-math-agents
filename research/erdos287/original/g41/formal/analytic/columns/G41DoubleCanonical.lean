import G41DoubleRates
import G41DoublePhi

/-! Explicit first Poisson height, including the case of an empty
frequency range. The ideal height is S R²/M at the complete moving
length R. The guard uses only a 10⁻⁶ margin on S R/M. -/
noncomputable section
namespace Gap287.G41.Double
open Real
set_option maxHeartbeats 1800000

namespace Rates
variable {v S R M : ℝ}

def order : ℕ := 10^20

theorem orderMin : 2 ≤ order := by unfold order; norm_num

def guard (v : ℝ) := exp (v/10^6)

def height (v S R M : ℝ) := exp (v/10^14) * S * R^2 / M

def ratio (v : ℝ) := exp (-v/(2*10^14))

theorem large (h : Height v) : (10:ℝ)^24 ≤ v := by
  rw [← log_le_log_iff (by norm_num) (pos h),log_pow]
  push_cast
  linarith only [h.large,log_le_self (by norm_num : (0:ℝ) ≤ 10)]

theorem smallPower (h : Height v) : 10^20 * v^(0.038:ℝ) ≤ v := by
  have p := pos h
  rw [← log_le_log_iff (by positivity) p,
    log_mul (by norm_num) (by positivity),log_rpow p,log_pow]
  push_cast
  linarith only [h.large,log_le_self (by norm_num : (0:ℝ) ≤ 10)]

theorem amplitudeCost (h : Height v) : amplitude order 2 ≤ weights v := by
  apply le_trans _ (polynomial h)
  apply le_trans _ (pow_le_pow_right₀ h.one (show 2 ≤ (2^40:ℕ) by norm_num))
  exact le_trans (show amplitude order 2 ≤ ((10:ℝ)^24)^2 by
    unfold amplitude order
    norm_num) (pow_le_pow_left₀ (by norm_num) (large h) _)

theorem ratioCost (h : Height v) :
    16*((order:ℝ)+1)*ratio v ≤ exp (-v/10^15) := by
  have a : 16*((order:ℝ)+1) ≤ exp (v^(0.038:ℝ)) := by
    rw [← log_le_log_iff (by positivity) (exp_pos _),log_exp]
    have t : 16*((order:ℝ)+1) ≤ (10:ℝ)^24 := by unfold order; norm_num
    apply (log_le_log (by positivity) t).trans
    rw [log_pow]
    push_cast
    linarith only [h.large,logPower h,log_le_self (by norm_num : (0:ℝ) ≤ 10)]
  apply (mul_le_mul_of_nonneg_right a (show 0 ≤ ratio v from (exp_pos _).le)).trans
  rw [ratio,← exp_add,exp_le_exp]
  linarith only [smallPower h,pos h]

theorem guardWeak (h : Height v) : tolerance v ≤ guard v :=
  exp_le_exp.mpr (by linarith only [pos h])

theorem guardWeights (h : Height v) :
    weights v ^ 3 ≤ exp (v/10^14)*ratio v := by
  rw [weights,ratio,← exp_nat_mul,← exp_add,exp_le_exp]
  push_cast
  linarith only [smallPower h,pos h]

theorem heightPos (v : ℝ) (sp : 0 < S) (rp : 0 < R) (mp : 0 < M) :
    0 < height v S R M := by unfold height; positivity

theorem heightBound (h : Height v) (sp : 0 < S) (rp : 0 < R) (mp : 0 < M)
    (qm : S*R*guard v ≤ M) : height v S R M * tolerance v ≤ R := by
  have a : exp (v/10^14)*tolerance v ≤ guard v := by
    rw [tolerance,guard,← exp_add,exp_le_exp]
    linarith only [pos h]
  rw [height,div_mul_eq_mul_div,div_le_iff₀ mp]
  calc
    _ = R*(S*R*(exp (v/10^14)*tolerance v)) := by ring
    _ ≤ R*(S*R*guard v) := by gcongr
    _ ≤ _ := by gcongr

theorem heightUpper (h : Height v) (s1 : 1 ≤ S) (rp : 0 < R) (mp : 0 < M)
    (qm : S*R*guard v ≤ M) (mu : M ≤ exp (3*v)) :
    height v S R M ≤ exp (3*v) := by
  have sp := zero_lt_one.trans_le s1
  have g : 1 ≤ guard v := one_le_exp (by linarith only [pos h])
  have t : 1 ≤ tolerance v := one_le_exp (by linarith only [pos h])
  have r : R ≤ M := le_trans
    (le_mul_of_one_le_right rp.le g)
    (le_trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left rp.le
      s1) (zero_le_one.trans g)) qm)
  exact (le_mul_of_one_le_right (heightPos v sp rp mp).le t).trans
    ((heightBound h sp rp mp qm).trans (r.trans mu))

theorem heightRatio (h : Height v) (sp : 0 < S) (rp : 0 < R) (mp : 0 < M)
    {s U : ℕ} (su : (s:ℝ) ≤ weights v*S) (up : (U:ℝ) ≤ weights v*R) :
    (s:ℝ)*(U:ℝ)^2 ≤ M*height v S R M*ratio v := by
  have p := zero_lt_one.trans_le (weightOne h)
  calc
    _ ≤ weights v*S*(weights v*R)^2 := by gcongr
    _ = weights v^3*(S*R^2) := by ring
    _ ≤ exp (v/10^14)*ratio v*(S*R^2) :=
      mul_le_mul_of_nonneg_right (guardWeights h) (by positivity)
    _ = _ := by unfold height; field_simp

#print axioms amplitudeCost
#print axioms ratioCost
#print axioms heightBound
#print axioms heightUpper
#print axioms heightRatio
end Rates
end Gap287.G41.Double
