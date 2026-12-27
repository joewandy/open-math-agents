import Mathlib

/-!
The numerical estimates needed at the floor of N^0.99. They are stated
in terms of natural numbers and real logarithms.
-/

noncomputable section
namespace Gap287.G23.DivisorLoss

open Finset Real
open scoped Classical


def limit (N : ℕ) : ℕ := ⌊(N:ℝ)^(0.99:ℝ)⌋₊

structure Scale (N T : ℕ) : Prop where
  large : 10^18 ≤ log N
  positive : 0 < T
  order : T ≤ N
  high : 0.989 * log N ≤ log T

variable {N T : ℕ}

theorem huge (big : 10^18 ≤ log N) : (10^18:ℝ) ≤ N :=
  big.trans (log_le_self (Nat.cast_nonneg _))

theorem scale (big : 10^18 ≤ log N) : Scale N (limit N) := by
  have np : (1:ℝ) ≤ N := by linarith only [huge big]
  have a : (1:ℝ) ≤ (N:ℝ)^(0.99:ℝ) := one_le_rpow np (by norm_num)
  have t : 0 < limit N := Nat.floor_pos.mpr a
  have t1 : (1:ℝ) ≤ limit N := by exact_mod_cast t
  have b : (N:ℝ)^(0.99:ℝ) ≤ N :=
    (rpow_le_rpow_of_exponent_le np (by norm_num : (0.99:ℝ) ≤ 1)).trans_eq (rpow_one _)
  have tb : (limit N:ℝ) ≤ N := (Nat.floor_le (zero_le_one.trans a)).trans b
  refine ⟨big,t,by exact_mod_cast tb,?_⟩
  have lo : (N:ℝ)^(0.99:ℝ) ≤ 2*(limit N:ℝ) := by
    have h : (N:ℝ)^(0.99:ℝ) < (limit N:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [h,t1]
  have g := log_le_log (zero_lt_one.trans_le a) lo
  rw [log_rpow (zero_lt_one.trans_le np),log_mul (by norm_num) (by positivity)] at g
  linarith only [g,big,log_two_lt_d9]

theorem scale_cost (s : Scale N T) :
    log N - log T + 6 ≤ 0.012 * log T := by
  linarith only [s.large,s.high]

theorem scale_log (s : Scale N T) : 0 < log T := by
  linarith only [s.large,s.high]

theorem scale_root (s : Scale N T) : 1000 * (N.sqrt:ℝ) ≤ T := by
  have tp : (0:ℝ) < T := Nat.cast_pos.mpr s.positive
  rcases (Nat.zero_le N.sqrt).eq_or_lt with e|hp
  · rw [← e,Nat.cast_zero,mul_zero]
    exact tp.le
  have p : (0:ℝ) < N.sqrt := Nat.cast_pos.mpr hp
  have sq : (N.sqrt:ℝ)*(N.sqrt:ℝ) ≤ N := by exact_mod_cast Nat.sqrt_le N
  have g := log_le_log (mul_pos p p) sq
  rw [log_mul p.ne' p.ne'] at g
  apply (log_le_log_iff (by positivity) tp).mp
  rw [log_mul (by norm_num) p.ne']
  linarith only [g,s.large,s.high,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1000)]

#print axioms huge
#print axioms scale
#print axioms scale_cost
#print axioms scale_log
#print axioms scale_root
end Gap287.G23.DivisorLoss
end
