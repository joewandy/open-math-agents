import G41Forms
import G41Family
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Arithmetic at the announced cutoff. No prime-count or moment hypothesis is used. -/
namespace Gap287.G41.Forms
open Finset Real

set_option maxHeartbeats 2000000

variable (b : Forms) {M i n : ℕ}

private lemma thresholdLog {R : ℕ} (bound : Family.threshold R ≤ M) :
    (0.69:ℝ)*R - 1 < log (log (M:ℝ)) := by
  have start : (2:ℝ)^(2^R : ℕ) ≤ M := by
    unfold Family.threshold at bound
    exact_mod_cast bound
  have al := log_le_log (by positivity) start
  rw [log_pow] at al
  have lo : (0.69:ℝ) < log 2 := by linarith only [log_two_gt_d9]
  have ll : -1 < log (log 2) := by
    rw [lt_log_iff_exp_lt (by linarith), exp_neg, inv_lt_iff_one_lt_mul₀ (exp_pos _)]
    nlinarith only [lo,exp_one_gt_d9]
  have ar := log_le_log (mul_pos (by positivity) (by linarith)) al
  rw [log_mul (by positivity) (by linarith)] at ar
  push_cast at ar
  rw [log_pow] at ar
  linarith only [ll, ar, mul_le_mul_of_nonneg_left lo.le (Nat.cast_nonneg (α := ℝ) R)]

theorem kLower : 2 ≤ b.k := by
  rw [b.size]
  exact (by decide +kernel)

theorem kLog : log (b.k:ℝ) < 0.7*4083 := by
  have h : b.k ≤ 2^4083 := by rw [b.size]; decide +kernel
  have k := b.kLower
  have bound := log_le_log (by exact_mod_cast (show 0 < b.k by omega))
    (show (b.k:ℝ) ≤ 2^4083 by exact_mod_cast h)
  rw [log_pow] at bound
  norm_num at bound
  linarith only [bound, log_two_lt_d9]

variable (big : Family.threshold (Family.exponent 4083 4079) ≤ M)
include big

theorem large : 10000 < M := by
  have bound (R : ℕ) (h : 4 ≤ R) (ok : Family.threshold R ≤ M) : 10000 < M := by
    have lo := Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) h
    have val := Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) lo
    exact (by decide : 10000 < (2:ℕ)^(2^4 : ℕ)).trans_le (val.trans ok)
  exact bound _ (by decide +kernel) big

theorem scaleStrong : 6000*4083*(b.k:ℝ)^2 < log (log (M:ℝ)) := by
  have h : 0.69*↑(10000*4083*b.k^2 : ℕ) - 1 < log (log (M:ℝ)) := by
    rw [b.size]
    exact thresholdLog big
  push_cast at h
  have k : (2:ℝ) ≤ b.k := by exact_mod_cast b.kLower
  nlinarith only [h,k]

theorem scale : 5000*4083*(b.k:ℝ)^2 < log (log (M:ℝ)) := by
  linarith only [b.scaleStrong big, sq_nonneg (b.k:ℝ)]

include b in
theorem logLarge : 100000 < log (M:ℝ) := by
  have pos : 1 < (M:ℝ) := by exact_mod_cast (show 1 < M by have := large big; omega)
  have k : (2:ℝ) ≤ b.k := by exact_mod_cast b.kLower
  nlinarith only [b.scale big, log_le_self (log_pos pos).le, k]

theorem coeff (hi : i ∈ range b.k) :
    (b.c i:ℝ) < log (M:ℝ) ^ (1 / 8 : ℝ) := by
  have l : 0 < log (M:ℝ) := by linarith only [b.logLarge big]
  have p : (0:ℝ) < b.c i := by exact_mod_cast b.cp i hi
  have h := log_lt_log p
    (show (b.c i:ℝ) < (b.k:ℝ)^(1000*b.k^2 : ℕ) by exact_mod_cast b.cb i hi)
  rw [log_pow] at h
  push_cast at h
  rw [← log_lt_log_iff p (rpow_pos_of_pos l _), log_rpow l]
  linarith only [h, mul_lt_mul_of_pos_left b.kLog
    (show (0:ℝ) < (b.k:ℝ)^2 by have := b.kLower; positivity), b.scaleStrong big,
    sq_nonneg (b.k:ℝ)]

/-- The intercept and every shift cost less than one ten-thousandth of S M. -/
theorem offset (hi : i ∈ range b.k) : 10000*(b.u+b.h i) < b.S*M := by
  have k : (2:ℝ) ≤ b.k := by exact_mod_cast b.kLower
  have s := b.sp
  have d := b.dp
  have pd : (0:ℝ) < b.D := by exact_mod_cast (show 0 < b.D by omega)
  have bd := log_lt_log pd
    (show (b.D:ℝ) < (b.k:ℝ)^(1000*b.k^3 : ℕ) by exact_mod_cast b.db)
  rw [log_pow] at bd
  push_cast at bd
  have sL := b.scale big
  have t : 100000 < log (log (M:ℝ)) := by nlinarith only [sL,k]
  have l : 0 < log (M:ℝ) := by linarith only [b.logLarge big]
  have total : log (b.D:ℝ) < b.k * log (log (M:ℝ)) := by
    have kl := mul_lt_mul_of_pos_left b.kLog (show 0 < (b.k:ℝ)^3 by positivity)
    have sl := mul_lt_mul_of_pos_left sL (show (0:ℝ) < b.k by linarith)
    linarith only [bd,kl,sl,show 0 < (b.k:ℝ)^3 by positivity]
  have room := pow_div_factorial_le_exp _ (show 0 ≤ log (log (M:ℝ)) by linarith) 2
  rw [exp_log l] at room
  norm_num [Nat.factorial] at room
  have lim : 4*b.k + 1 < log (log (M:ℝ)) := by nlinarith only [sL,k]
  have mpos : (0:ℝ) < M := by exact_mod_cast (show 0 < M by have := large big; omega)
  have small : (20000:ℝ)*b.D < M := by
    rw [← log_lt_log_iff (by positivity) mpos, log_mul (by norm_num) pd.ne']
    linarith only [total, room, t, sq_nonneg (log (log (M:ℝ))), log_le_self (by norm_num : (0:ℝ) ≤ 20000),
      mul_lt_mul_of_pos_right lim (show 0 < log (log (M:ℝ)) by linarith)]
  have smallN : 20000*b.D < M := by exact_mod_cast small
  have top : M ≤ b.S*M := by simpa using Nat.mul_le_mul_right M s
  have sh := b.shortShift hi
  have up := b.up
  omega

theorem tiny (hi : i ∈ range b.k) :
    100*(b.c i:ℝ) < log (M:ℝ) ∧ 3*(b.c i:ℝ)^2 < log (M:ℝ) := by
  have L := b.logLarge big
  have c : (1:ℝ) ≤ b.c i := by exact_mod_cast (show 1 ≤ b.c i from b.cp i hi)
  have h := b.coeff big hi
  have bound : (b.c i:ℝ)^8 < log (M:ℝ) := by
    have hc := pow_lt_pow_left₀ h (by positivity) (by decide : (8:ℕ) ≠ 0)
    rw [← rpow_mul_natCast (by linarith : 0 ≤ log (M:ℝ)),
      show (1/8:ℝ)*↑(8:ℕ) = 1 by norm_num, rpow_one] at hc
    exact hc
  have u := (pow_le_pow_right₀ c (show 4 ≤ 8 by decide)).trans_lt bound
  have v := (pow_le_pow_right₀ c (show 2 ≤ 8 by decide)).trans_lt bound
  constructor
  · linarith only [L, v, sq_nonneg ((b.c i:ℝ)-100)]
  · linarith only [L, u, sq_nonneg ((b.c i:ℝ)^2-3)]

omit big in
private lemma goodOfSmall {c p : ℕ} (hp : p.Prime) (cp : 0 < c)
    (mpos : 0 < M) (mul : M < c*p)
    (small : 100*(c:ℝ) < log (M:ℝ) ∧ 3*(c:ℝ)^2 < log (M:ℝ)) :
    G32.GoodPrime M p ∧ (M:ℝ)^(0.99:ℝ) < (p:ℝ) := by
  have pc : (0:ℝ) < c := by exact_mod_cast cp
  have pp : (0:ℝ) < p := by exact_mod_cast hp.pos
  have pm : (0:ℝ) < M := by exact_mod_cast mpos
  have cc : c*c < M := by
    have v : (c:ℝ)*c < M := by
      linarith only [small.2, log_le_self pm.le, sq_nonneg (c:ℝ)]
    exact_mod_cast v
  have less : c < p := Nat.lt_of_mul_lt_mul_left (cc.trans mul)
  have mlt : M/p < c := (Nat.div_lt_iff_lt_mul hp.pos).mpr mul
  have hpow : c^(c+2) < M := by
    have v : (c:ℝ)^(c+2) < M := by
      rw [← log_lt_log_iff (by positivity) pm, log_pow]
      push_cast
      have e : (1:ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c from cp)
      nlinarith only [small.2,e,mul_le_mul_of_nonneg_left (log_le_self pc.le)
        (show (0:ℝ) ≤ (c:ℝ)+2 by positivity)]
    exact_mod_cast v
  have fac : (M/p).factorial ≤ c^c :=
    (Nat.factorial_le_pow _).trans ((Nat.pow_le_pow_left mlt.le _).trans
      (Nat.pow_le_pow_right cp mlt.le))
  have f : (M/p).factorial * (M/p) < p := by
    apply Nat.lt_of_mul_lt_mul_left (a := c)
    refine lt_of_le_of_lt ?_ (hpow.trans mul)
    rw [pow_succ, pow_succ, Nat.mul_comm c]
    exact Nat.mul_le_mul_right c (Nat.mul_le_mul fac mlt.le)
  refine ⟨⟨hp, mul.trans (Nat.mul_lt_mul_of_pos_right less hp.pos), f⟩, ?_⟩
  rw [← log_lt_log_iff (rpow_pos_of_pos pm _) pp, log_rpow pm]
  have bigger := log_lt_log pm (show (M:ℝ) < (c:ℝ)*p by exact_mod_cast mul)
  rw [log_mul pc.ne' pp.ne'] at bigger
  linarith only [small.1, bigger, log_le_self pc.le]

omit big in
theorem over (hi : i ∈ range b.k) (hn : n ∈ b.sample M) : M < b.c i * b.T i n := by
  rw [b.eqn i hi]
  have lo := (b.interval hn).1
  have cap : M ≤ b.S*M := by simpa using Nat.mul_le_mul_right M b.sp
  omega

theorem hit (hi : i ∈ range b.k) (hn : n ∈ b.sample M) (prime : (b.T i n).Prime) :
    G32.GoodPrime M (b.T i n) ∧ (M:ℝ)^(0.99:ℝ) < (b.T i n:ℝ) :=
  goodOfSmall prime (b.cp i hi) (lt_trans (by decide) (large big)) (b.over hi hn)
    (b.tiny big hi)

#print axioms kLower
#print axioms kLog
#print axioms large
#print axioms scaleStrong
#print axioms scale
#print axioms logLarge
#print axioms coeff
#print axioms offset
#print axioms tiny
#print axioms over
#print axioms hit
end Gap287.G41.Forms
