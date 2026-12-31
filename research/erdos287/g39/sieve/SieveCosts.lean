import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Gap287.Sieve

/-- The recurrence for the decaying envelope in (L7).
All terms are normalized by h(s). The inputs encode (L3), (L5), (L6)
and the bound on the continuous integral. -/
theorem step (base atom cont delta remainder : ℝ)
    (hb : base ≤ 81 * (1/10^15))
    (ha : atom ≤ 4 * (1+1/10^15) * (1/10^15) * (2000+1/10^8))
    (hc : cont ≤ 0.99 * 2000)
    (hd : delta ≤ 0.99 * (1/10^8))
    (he : remainder ≤ base + atom + ((1+1/10^15)^2 - 1) * cont +
      (1+1/10^15)^2 * delta) :
    remainder < 1/10^8 := by
  linarith

/-- Lower bound on a positive power used for the printed tail ratio. -/
theorem bernoulli (x : ℝ) (hx : 1-1/30000 ≤ x) (n : ℕ) :
    1 - (n : ℝ)/30000 ≤ x^n := by
  have hx0 : 0 ≤ x := by linarith
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hx1 := mul_le_mul_of_nonneg_left hx (pow_nonneg hx0 n)
    rw [pow_succ, Nat.cast_succ]
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith

/-- For both printed indices the single summand is already too large.
The parameter e is the base of natural logs and g stands for exp(0.2). -/
theorem printed (e g : ℝ) (el : 5/2 ≤ e) (gl : 0 ≤ g) (gu : g ≤ 2)
    (n : ℕ) (hn : n ≤ 500) :
    3 < 8 * e / 6 * (0.9607 / (0.9607 + (g + 0.9607)/10^5))^n := by
  have pos : 0 < 0.9607 + (g + 0.9607)/10^5 := by linarith
  have ratio : 1-1/30000 ≤ 0.9607 / (0.9607 + (g + 0.9607)/10^5) :=
    (le_div_iff₀ pos).mpr (by linarith)
  have hpow := bernoulli _ ratio n
  have nc : (n : ℝ) ≤ 500 := by exact_mod_cast hn
  have lower : (59:ℝ)/60 ≤ (0.9607 / (0.9607 + (g + 0.9607)/10^5))^n := by
    linarith
  have he : (0:ℝ) ≤ 8 * e / 6 := by linarith
  have prod := mul_le_mul_of_nonneg_left lower he
  linarith

#print axioms step
#print axioms bernoulli
#print axioms printed

end Gap287.Sieve
