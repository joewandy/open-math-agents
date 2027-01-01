import G41MarkHeight
import G41Divisors

/-! The height estimate pays for every divisor factor at once.
The exponent 40000 (2k+1) keeps the same bound even at small k. -/
noncomputable section
namespace Gap287.G41.Endpoint
open Finset Real Marked
set_option maxHeartbeats 1800000

variable {x : ℝ} {k q v : ℕ}

private lemma threshold (h : Height k (log x)) (xp : 0 < x) :
    (2:ℝ)^(2^(3*((2*k+1)*40000)) : ℕ) ≤ x := by
  let m := (2*k+1)*40000
  have lp := zero_lt_one.trans_le h.vp
  have le : log 2 ≤ 1 := by linarith only [log_two_lt_d9]
  have inner : ((2^(3*m):ℕ):ℝ) ≤ log x := by
    push_cast
    rw [← log_le_log_iff (by positivity) lp,log_pow]
    refine (mul_le_of_le_one_right (by positivity) le).trans (le_trans ?_ h.guard.le)
    unfold m
    push_cast
    nlinarith only [h.kp]
  rw [← log_le_log_iff (by positivity) xp,log_pow]
  exact (mul_le_of_le_one_right (by positivity) le).trans inner

/-- Pointwise price on the complete endpoint range, independent of v. -/
theorem weight (h : Height k (log x)) (xp : 0 < x) (hq : q ∈ moduli v x) :
    loss k q ≤ x^(0.00005:ℝ) := by
  have qx : (q:ℝ) ≤ x := by
    apply (memModuli.mp hq).1.2.trans
    rw [← log_le_log_iff (exp_pos _) xp,log_exp]
    linarith only [h.vp]
  let m := (2*k+1)*40000
  have mp : 0 < m := by unfold m; positivity
  have g := (Divisors.globalBound (n := q) mp).trans (Nat.mul_le_mul_right q (Divisors.allowance m))
  unfold loss
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (40000:ℕ) ≠ 0)).mp
  rw [← pow_mul,← rpow_mul_natCast xp.le]
  calc
    _ ≤ (2:ℝ)^(2^(3*m) : ℕ) * (q:ℝ) := by exact_mod_cast g
    _ ≤ x*x := mul_le_mul (threshold h xp) qx (by positivity) xp.le
    _ = _ := by rw [show (0.00005:ℝ) * (40000:ℕ) = 2 by norm_num,rpow_two,sq]

#print axioms weight
end Gap287.G41.Endpoint
