import Mathlib

/-!
Numerical bounds for the stated scale. All powers, logarithms and
rounding are interpreted in Lean, with no floating point inputs.
-/

noncomputable section
namespace Gap287.G23.OddSupport

open Finset Real
open scoped Classical

structure Scale (n x : ℕ) (a b Z : ℝ) : Prop where
  np : 0 < (n:ℝ)
  ap : 0 < a
  log_n : log n = a
  log_a : log a = b
  large : 300 ≤ b
  lower : 100000000*a*b ≤ x
  upper : (x:ℝ) ≤ 110000000*a*b
  threshold : Z = a / (10^20*b^3)

variable {n x p : ℕ} {a b Z : ℝ}

theorem make_scale (hn : log n = a) (ha : log a = b) (large : 300 ≤ b) :
    Scale n ⌈100000000*a*b⌉₊ a b (a / (10^20*b^3)) := by
  have np : 0 < n := by
    by_contra! e
    have z : n = 0 := by omega
    simp [z] at hn
    simp [← hn] at ha
    linarith
  have an : 0 ≤ a := hn ▸ log_nonneg (by exact_mod_cast (show 1 ≤ n from np))
  have ba : b ≤ a := ha ▸ log_le_self an
  have ap : 0 < a := by linarith
  have bp : 0 < b := by linarith
  refine ⟨by exact_mod_cast np, ap, hn, ha, large, Nat.le_ceil _, ?_, rfl⟩
  have rounded := Nat.ceil_lt_add_one (show 0 ≤ 100000000*a*b by positivity)
  have ab : 1 ≤ a*b := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  linarith only [ab,rounded]

theorem Scale.bp (s : Scale n x a b Z) : 0 < b := by linarith [s.large]

theorem Scale.ba (s : Scale n x a b Z) : b ≤ a := by
  rw [← s.log_a]
  exact log_le_self s.ap.le

theorem Scale.xp (s : Scale n x a b Z) : 0 < x := by
  have := s.ap
  have := s.bp
  exact Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) s.lower)

theorem Scale.zp (s : Scale n x a b Z) : 0 < Z := by
  rw [s.threshold]
  have := s.ap
  have := s.bp
  positivity

theorem log_b_upper (large : 300 ≤ b) : log b ≤ 0.03*b := by
  have bp : 0 < b := by linarith
  have small := log_le_self (show 0 ≤ b/100 by positivity)
  rw [log_div bp.ne' (by norm_num)] at small
  have c : log 100 ≤ log ((2:ℝ)^7) := log_le_log (by norm_num) (by norm_num)
  rw [log_pow] at c
  norm_num at c
  linarith [Real.log_two_lt_d9]

theorem Scale.growth (s : Scale n x a b Z) : 10^23*b^4 ≤ a := by
  have := s.bp
  apply (log_le_log_iff (by positivity) s.ap).mp
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, s.log_a]
  norm_num
  linarith only [log_le_self (by norm_num : (0:ℝ) ≤ 10), s.large, log_b_upper s.large]

theorem Scale.wide (s : Scale n x a b Z) : 10^20*b ≤ a := by
  have bb : b ≤ b^4 := le_self_pow₀ (by linarith [s.large]) (by norm_num)
  linarith only [s.growth, bb, s.bp]

theorem Scale.zlarge (s : Scale n x a b Z) : 1000*b ≤ Z := by
  have := s.bp
  rw [s.threshold, le_div_iff₀ (by positivity)]
  linarith only [s.growth]

theorem Scale.log_x (s : Scale n x a b Z) : log x ≤ 1.1*b := by
  have := s.ap
  have := s.bp
  have h := log_le_log (by exact_mod_cast s.xp) s.upper
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    s.log_a] at h
  have c : log 110000000 ≤ log ((2:ℝ)^27) := log_le_log (by norm_num) (by norm_num)
  rw [log_pow] at c
  norm_num at c
  linarith only [s.large, log_b_upper s.large, c, h, Real.log_two_lt_d9]

theorem Scale.test (s : Scale n x a b Z) (hi : 0.9*(n:ℝ) < p) :
    x < p ∧ 2*a/3 ≤ log p := by
  have pp : 0 < (p:ℝ) := by linarith [s.np]
  have low := log_le_log s.np (show (n:ℝ) ≤ 2*p by linarith [s.np])
  rw [log_mul (by norm_num) pp.ne', s.log_n] at low
  have lh : 2*a/3 ≤ log p := by
    linarith only [s.ba, s.large, low, Real.log_two_lt_d9]
  refine ⟨?_,lh⟩
  have l : log x < log p := by linarith only [s.log_x, s.wide, lh, s.bp]
  exact_mod_cast (log_lt_log_iff (by exact_mod_cast s.xp) pp).mp l

theorem Scale.tail (s : Scale n x a b Z) : 10^9*b*a^90 ≤ exp (Z/2) := by
  have := s.ap
  have := s.bp
  apply (log_le_iff_le_exp (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, s.log_a]
  norm_num
  linarith only [s.large, log_le_self (by norm_num : (0:ℝ) ≤ 10),
    log_b_upper s.large, s.zlarge]

theorem Scale.budget (s : Scale n x a b Z) :
    2*(1 + 3*n*x/a) ≤ 10^9*(n:ℝ)*b := by
  have cost : 3*n*x/a ≤ 330000000*(n:ℝ)*b := by
    rw [div_le_iff₀ s.ap]
    linarith only [mul_le_mul_of_nonneg_left s.upper s.np.le]
  have n1 : 1 ≤ (n:ℝ) := ((log_pos_iff s.np.le).mp (by rw [s.log_n]; exact s.ap)).le
  have nb : 1 ≤ (n:ℝ)*b := one_le_mul_of_one_le_of_one_le n1 (by linarith [s.large])
  linarith only [cost,nb]

theorem Scale.rare (s : Scale n x a b Z) {q : ℝ} (qn : 0 ≤ q)
    (bound : q * exp (Z/2) ≤ 2*(1 + 3*n*x/a)) : q ≤ n / a^90 := by
  have := s.ap
  have := s.bp
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < (10:ℝ)^9*b by positivity)
  linarith only [mul_le_mul_of_nonneg_left s.tail qn, bound, s.budget]

#print axioms make_scale
#print axioms Scale.bp
#print axioms Scale.ba
#print axioms Scale.xp
#print axioms Scale.zp
#print axioms log_b_upper
#print axioms Scale.growth
#print axioms Scale.wide
#print axioms Scale.zlarge
#print axioms Scale.log_x
#print axioms Scale.test
#print axioms Scale.tail
#print axioms Scale.budget
#print axioms Scale.rare
end Gap287.G23.OddSupport
end
