import Erdos287.DivisorTuples

/-! Scalar bounds for the sizes in the first square. The logarithmic guard
is implied by the G41 marked height even at the smallest k in that structure. -/
noncomputable section
namespace Gap287.G41.Double
open Real
set_option maxHeartbeats 2000000

namespace Rates

def weights (v : ℝ) := exp (v^(0.038:ℝ))
def cutoff (v : ℝ) := exp (v^(0.045:ℝ))
def discard (v : ℝ) := ⌊exp (v^(0.07:ℝ))⌋₊
def conductor (v : ℝ) := ⌊exp (v^(0.1:ℝ))⌋₊
def saving (v : ℝ) := exp (-(v^(0.15:ℝ)))
def tolerance (v : ℝ) := exp (v/10^7)

structure Height (v : ℝ) : Prop where
  one : 1 ≤ v
  large : 10^7 ≤ log v

variable {v : ℝ}
variable (h : Height v)
include h

theorem pos : 0 < v := zero_lt_one.trans_le h.one

theorem logPos : 0 < log v := lt_of_lt_of_le (by norm_num) h.large

theorem size : 1000 ≤ v := by
  linarith only [h.large,log_le_self (pos h).le]

theorem weightOne : 1 ≤ weights v :=
  Real.one_le_exp (Real.rpow_nonneg (pos h).le _)

theorem cutoffOne : 1 ≤ cutoff v :=
  Real.one_le_exp (Real.rpow_nonneg (pos h).le _)

theorem logPower : 2^40*log v ≤ v^(0.038:ℝ) := by
  have p := logPos h
  have q : log (log v) ≤ 100 + log v / 100 := by
    have l := log_le_self (show (0:ℝ) ≤ log v/100 by positivity)
    rw [log_div p.ne' (by norm_num)] at l
    linarith only [l,log_le_self (by norm_num : (0:ℝ) ≤ 100)]
  rw [← log_le_log_iff (by positivity) (rpow_pos_of_pos (pos h) _),
    log_mul (by norm_num) p.ne',log_pow,log_rpow (pos h)]
  push_cast
  linarith only [h.large,q,log_le_self (by norm_num : (0:ℝ) ≤ 2)]

theorem polynomial : v^(2^40:ℕ) ≤ weights v := by
  have p := pos h
  rw [weights,← log_le_log_iff (by positivity) (exp_pos _),log_pow,log_exp]
  push_cast
  have t := logPower h
  norm_num at t ⊢
  exact t

theorem logAllowance {N : ℕ} (nl : log N ≤ 2*v) :
    1+log N ≤ weights v := by
  have p := pos h
  apply le_trans _ (polynomial h)
  apply le_trans _ (pow_le_pow_right₀ h.one (show 2 ≤ (2^40:ℕ) by norm_num))
  nlinarith only [size h,nl]

theorem momentAllowance {x : ℝ} (xp : 0 < x) (e : log x = v)
    (L : ℝ) (lp : 0 ≤ L) (p : ℕ) (hp : p ≤ 4) :
    (2+v)^(8*p) * (L * (1+log (256*x))^(2^(8*p):ℕ)) ≤ weights v^2 * L := by
  have v1 := h.one
  have v0 := pos h
  have a : 2+v ≤ v^2 := by nlinarith only [size h]
  have c : 1+log (256*x) ≤ v^2 := by
    rw [log_mul (by norm_num) xp.ne',e]
    nlinarith only [size h,log_le_self (by norm_num : (0:ℝ) ≤ 256)]
  have q : 0 ≤ 1+log (256*x) := by
    rw [log_mul (by norm_num) xp.ne',e]
    exact add_nonneg zero_le_one (add_nonneg (log_nonneg (by norm_num)) v0.le)
  have n : 2*(8*p+2^(8*p)) ≤ (2^40:ℕ) := by
    have b : 8*p ≤ 32 := by omega
    have t : (2:ℕ)^(8*p) ≤ 2^32 := Nat.pow_le_pow_right (by decide) b
    omega
  rw [mul_comm L,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ lp
  calc
    _ ≤ (v^2)^(8*p) * (v^2)^(2^(8*p):ℕ) := by gcongr
    _ = v^(2*(8*p+2^(8*p)):ℕ) := by rw [← pow_add,← pow_mul]
    _ ≤ v^(2^40:ℕ) := pow_le_pow_right₀ v1 n
    _ ≤ _ := (polynomial h).trans (le_self_pow₀ (weightOne h) (by decide))

theorem hierarchy :
    1000*v^(0.038:ℝ) ≤ v^(0.045:ℝ) ∧
    4*v^(0.045:ℝ) ≤ v^(0.07:ℝ) ∧
    v^(0.07:ℝ) ≤ v^(0.1:ℝ) ∧
    4*v^(0.1:ℝ) ≤ v^(0.15:ℝ) ∧
    10^10*v^(0.15:ℝ) ≤ v := by
  have p := pos h
  refine ⟨?_,?_,rpow_le_rpow_of_exponent_le h.one (by norm_num),?_,?_⟩
  · rw [← log_le_log_iff (by positivity) (by positivity),
      log_mul (by norm_num) (by positivity),log_rpow p,log_rpow p]
    linarith only [h.large,log_le_self (by norm_num : (0:ℝ) ≤ 1000)]
  · rw [← log_le_log_iff (by positivity) (by positivity),
      log_mul (by norm_num) (by positivity),log_rpow p,log_rpow p]
    linarith only [h.large,log_le_self (by norm_num : (0:ℝ) ≤ 4)]
  · rw [← log_le_log_iff (by positivity) (by positivity),
      log_mul (by norm_num) (by positivity),log_rpow p,log_rpow p]
    linarith only [h.large,log_le_self (by norm_num : (0:ℝ) ≤ 4)]
  rw [← log_le_log_iff (by positivity) p,
    log_mul (by norm_num) (by positivity),log_rpow p,log_pow]
  push_cast
  linarith only [h.large,log_le_self (by norm_num : (0:ℝ) ≤ 10)]

theorem fit : 207*weights v^16 ≤ Real.sqrt (cutoff v) := by
  have u : 1 ≤ v^(0.038:ℝ) := one_le_rpow h.one (by norm_num)
  apply Real.le_sqrt_of_sq_le
  rw [weights,cutoff,← log_le_log_iff (by positivity) (by positivity),
    log_pow,log_mul (by norm_num) (by positivity),log_pow,log_exp,log_exp]
  push_cast
  linarith only [(hierarchy h).1,u,log_le_self (by norm_num : (0:ℝ) ≤ 207)]

omit h in
theorem floorGap {a b : ℝ} (ap : 0 ≤ a) (e : a+1 ≤ b) :
    exp a ≤ (⌊exp b⌋₊:ℝ) := by
  have t : 2*exp a ≤ exp b := by
    rw [mul_comm]
    apply le_trans _ (exp_le_exp.mpr e)
    rw [exp_add]
    exact mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp 1]) (exp_pos _).le
  have f : exp b < (⌊exp b⌋₊:ℝ)+1 := Nat.lt_floor_add_one _
  linarith only [t,f,Real.one_le_exp ap]

theorem divisor : cutoff v ^ 3 ≤ (discard v:ℝ) := by
  have t := hierarchy h
  have a : 1 ≤ v^(0.045:ℝ) := one_le_rpow h.one (by norm_num)
  rw [cutoff,← Real.exp_nat_mul,discard]
  apply floorGap (by positivity)
  push_cast
  linarith only [t.2.1,a]

theorem primitive : cutoff v ≤ (conductor v:ℝ) := by
  have t := hierarchy h
  have a : 1 ≤ v^(0.045:ℝ) := one_le_rpow h.one (by norm_num)
  exact floorGap (zero_le_one.trans a) (by linarith only [t.2.1,t.2.2.1,a])

theorem low : (conductor v:ℝ) * (weights v^4 * saving v) ≤ 1/cutoff v := by
  have t := hierarchy h
  have p := pos h
  have m := Nat.floor_le (show 0 ≤ exp (v^(0.1:ℝ)) from (exp_pos _).le)
  apply (mul_le_mul_of_nonneg_right m
    (by unfold saving; positivity : 0 ≤ weights v^4*saving v)).trans
  rw [weights,saving,cutoff,← Real.exp_nat_mul,← exp_add,← exp_add,one_div,← exp_neg,
    exp_le_exp]
  push_cast
  linarith only [t.1,t.2.1,t.2.2.1,t.2.2.2.1,rpow_pos_of_pos p (0.038:ℝ)]

theorem moderate : cutoff v^3 ≤ tolerance v := by
  have t := hierarchy h
  have p := pos h
  rw [cutoff,tolerance,← Real.exp_nat_mul,exp_le_exp]
  push_cast
  linarith only [t.2.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2,rpow_pos_of_pos p (0.045:ℝ)]

#print axioms momentAllowance
#print axioms fit
#print axioms divisor
#print axioms primitive
#print axioms low
#print axioms moderate
end Rates

namespace Rates
def ceiling (v S : ℝ) := max (conductor v) ⌈weights v * S * discard v⌉₊
variable {v S N : ℝ} (h : Height v)
include h

theorem divisorPos : 1 ≤ discard v := by
  exact_mod_cast ((one_le_pow₀ (n:=3) (cutoffOne h)).trans (divisor h))

theorem conductorPos : 1 ≤ conductor v := by
  exact_mod_cast ((cutoffOne h).trans (primitive h))

theorem joint : 2 * weights v * exp (v^(0.1:ℝ)) * cutoff v ≤ tolerance v := by
  have t := hierarchy h
  have a : 1 ≤ v^(0.038:ℝ) := one_le_rpow h.one (by norm_num)
  rw [weights,cutoff,tolerance,← log_le_log_iff (by positivity) (exp_pos _),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_exp,log_exp,log_exp,log_exp]
  linarith only [t.1,t.2.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2,a,
    log_le_self (by norm_num : (0:ℝ) ≤ 2)]

theorem ceilingBound (sp : 1 ≤ S) (sn : S*tolerance v ≤ N) :
    (ceiling v S:ℝ) * cutoff v ≤ N := by
  have d := Nat.floor_le (show 0 ≤ exp (v^(0.07:ℝ)) from (exp_pos _).le)
  have s : 0 < S := zero_lt_one.trans_le sp
  have p := zero_lt_one.trans_le (weightOne h)
  have b := zero_lt_one.trans_le (cutoffOne h)
  have up : (discard v:ℝ) ≤ exp (v^(0.1:ℝ)) :=
    d.trans (exp_le_exp.mpr (hierarchy h).2.2.1)
  have lo : 1 ≤ weights v*S*discard v := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (weightOne h) sp) (by exact_mod_cast divisorPos h)
  have top : (ceiling v S:ℝ) ≤ S*(2*weights v*exp (v^(0.1:ℝ))) := by
    rw [ceiling,Nat.cast_max]
    apply max_le
    · have t := Nat.floor_le (exp_pos (v^(0.1:ℝ))).le
      have u := one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 2) (weightOne h)
      exact t.trans ((le_mul_of_one_le_left (exp_pos _).le u).trans
        (le_mul_of_one_le_left (by positivity) sp))
    calc
      _ ≤ 2*(weights v*S*discard v) := by
        linarith only [lo,Nat.ceil_lt_add_one (zero_le_one.trans lo)]
      _ ≤ 2*(weights v*S*exp (v^(0.1:ℝ))) := by gcongr
      _ = _ := by ring
  exact (mul_le_mul_of_nonneg_right top b.le).trans
    (by rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left (joint h) s.le).trans sn)

omit h in
theorem ceilingCovers {s : ℕ} (su : (s:ℝ) ≤ weights v*S) : s * discard v ≤ ceiling v S := by
  apply le_trans _ (le_max_right _ _)
  exact_mod_cast ((mul_le_mul_of_nonneg_right su
    (Nat.cast_nonneg (discard v))).trans (Nat.le_ceil _))

omit h in
theorem conductorLe {q : ℕ} (e : q ≤ conductor v) : (q:ℝ) ≤ exp (v^(0.1:ℝ)) :=
  (Nat.cast_le.mpr e).trans (Nat.floor_le (exp_pos _).le)

#print axioms joint
#print axioms ceilingBound
end Rates
end Gap287.G41.Double
