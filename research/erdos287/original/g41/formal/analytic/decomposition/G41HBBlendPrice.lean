import G41HBBlendBudget

/-! The root coefficient is charged once, outside the separated sum.
The only cardinality restriction concerns the one assignment used. -/
noncomputable section
namespace Gap287.G41.HB.Blend
open Finset Real
open scoped Classical
set_option maxHeartbeats 2600000

variable {v V x : ℝ} {r k i j F t : ℕ} {w : Main.Data}
  {A : Roots.Assignment} {S : Finset Roots.Assignment} {c : Roots.Assignment → ℝ}

theorem ceiling_price (h : Marked.Height k v) :
    (⌈2*v^(0.03:ℝ)⌉₊:ℝ) ≤ 3*v^(0.03:ℝ) := by
  have e : 1 ≤ v^(0.03:ℝ) := one_le_rpow h.vp (by norm_num)
  apply (Nat.ceil_lt_add_one (show 0 ≤ 2*v^(0.03:ℝ) by linarith only [e])).le.trans
  linarith only [e]

theorem root_price (h : Marked.Height k v) (hp : 0 ≤ V) (lo : V ≤ v)
    (count : r ≤ ⌈2*v^(0.03:ℝ)⌉₊) :
    ((2:ℝ)^r)^2*(1+V)^(2*k) ≤ exp (v^(0.034:ℝ)) := by
  have vp := zero_lt_one.trans_le h.vp
  have u := productRoom h 0.032
  rw [show (0.002:ℝ)+0.032=0.034 by norm_num] at u
  have a := (Nat.cast_le (α:=ℝ)).mpr count
  have e : log (1+V) ≤ 110*v^(0.01:ℝ) :=
    (log_le_log (by positivity) (by linarith only [lo,h.vp] : 1+V ≤ 10*v)).trans (logRoom h)
  have ck := mul_le_mul (Cap.dim' h) e (log_nonneg (by linarith only [hp])) (rpow_pos_of_pos vp _).le
  rw [mul_left_comm _ 110,← rpow_add vp,show (0.005:ℝ)+0.01=0.015 by norm_num] at ck
  have ar := mul_le_mul (a.trans (ceiling_price h)) (le_trans log_two_lt_d9.le (by norm_num : (0.6931471808:ℝ) ≤ 1))
    (log_nonneg (by norm_num)) (by positivity)
  rw [← log_le_log_iff (by positivity) (exp_pos _),
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,log_exp]
  push_cast
  linarith only [u,ck,ar,rpow_nonneg vp.le (0.032:ℝ),
    rpow_le_rpow_of_exponent_le h.vp (by norm_num : (0.015:ℝ) ≤ 0.032),
    rpow_le_rpow_of_exponent_le h.vp (by norm_num : (0.03:ℝ) ≤ 0.032)]

theorem coefficient (h : Marked.Height w.b.k v) (hp : 0 ≤ w.v) (lo : w.v ≤ v)
    (expansion : Roots.Expansion w r i j S c) (mem : A ∈ S)
    (count : A.card ≤ ⌈2*v^(0.03:ℝ)⌉₊) :
    |c A| ≤ exp (v^(0.034:ℝ)) :=
  (expansion.bound _ mem).trans (root_price h hp lo count)

theorem coefficient_at (s : Center.Scale w.b.k w.v x F t)
    (expansion : Roots.Expansion w r i j S c) (mem : A ∈ S)
    (count : A.card ≤ ⌈2*(log x)^(0.03:ℝ)⌉₊) :
    ‖(c A:ℂ)‖ ≤ exp ((log x)^(0.034:ℝ)) := by
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact coefficient s.last (zero_le_one.trans s.height.vp) s.lo expansion mem count

theorem gateCharge {z : ℂ} {D : ℝ} (h : Marked.Height k v)
    (z₀ : ‖z‖ ≤ exp (v^(0.034:ℝ))) (d₀ : D ≤ gateCost v) :
    ‖z‖*D ≤ box v :=
  (mul_le_mul_of_nonneg_left d₀ (norm_nonneg z)).trans
    (mul_le_mul_of_nonneg_right z₀ (pow_pos (gate_pos h) _).le)

theorem gateLength (h : Marked.Height k v) (l : r ≤ 10^18) :
    (50*log (bound v))^r ≤ gateCost v := by
  have lo : (1:ℝ) ≤ 50*log (bound v) := by
    rw [bound,log_exp]
    linarith only [one_le_pow₀ (n:=3) h.vp]
  exact pow_le_pow_right₀ lo l

#print axioms ceiling_price
#print axioms root_price
#print axioms coefficient
#print axioms coefficient_at
#print axioms gateCharge
#print axioms gateLength
end Gap287.G41.HB.Blend
end
