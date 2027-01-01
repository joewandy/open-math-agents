import G41MarkHeight

/-! Numerical slack at the marked endpoint. Half of the unweighted
budget can be used to remove all higher prime powers. -/
noncomputable section
namespace Gap287.G41.Endpoint
open Real Marked
set_option maxHeartbeats 1800000

variable {x : ℝ} {k : ℕ}

private lemma growth (h : Height k (log x)) :
    log 20000000000000 + 8*log (1+log x) + 0.2*(log x)^(0.1:ℝ) ≤
      0.00045*log x := by
  have lp := zero_lt_one.trans_le h.vp
  have two : log 2 ≤ 1 := by linarith only [log_two_lt_d9]
  have big : 100000 ≤ (log x)^(0.1:ℝ) :=
    h.large.le.trans (rpow_le_rpow_of_exponent_le h.vp (by norm_num))
  have small : log (log x) ≤ (log x)^(0.1:ℝ) := by
    have ll := log_le_self (rpow_nonneg lp.le (0.005:ℝ))
    rw [log_rpow lp] at ll
    nlinarith only [ll,h.large,h.pay]
  have sum : log (1+log x) ≤ 1+(log x)^(0.1:ℝ) := by
    apply (log_le_log (by positivity) (show 1+log x ≤ 2*log x by linarith only [h.vp])).trans
    rw [log_mul (by norm_num) lp.ne']
    exact add_le_add two small
  have constant : log 20000000000000 ≤ 50 := by
    apply (log_le_log (by norm_num) (show (20000000000000:ℝ) ≤ 2^50 by norm_num)).trans
    rw [log_pow]
    push_cast
    linarith only [two]
  linarith only [sum,constant,big,h.small]

theorem reserve (h : Height k (log x)) (xp : 0 < x) :
    x^(0.00005:ℝ) * (20000000000000 * (1+log x)^8 * x^(1-0.0005:ℝ)) ≤ allowance x := by
  have lp := zero_lt_one.trans_le h.vp
  unfold allowance
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_rpow xp,log_mul (by positivity) (by positivity),log_rpow xp,
    log_mul (by positivity) (by positivity),log_pow,log_mul xp.ne' (by positivity),log_exp]
  push_cast
  linarith only [growth h]

#print axioms reserve
end Gap287.G41.Endpoint
