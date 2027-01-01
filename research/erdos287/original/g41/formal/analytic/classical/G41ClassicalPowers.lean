import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Actual logarithms, measured in nats. With w = log x, the four
parameters are w times the exponents in G41ClassicalPrice.smooth.
The Cauchy and q costs are recalculated with every q paid. -/
noncomputable section
namespace Gap287.G41.Smooth
open Real
set_option maxHeartbeats 3000000

structure Domain (w q ρ s m : ℝ) : Prop where
  pos : 1 ≤ w
  large : 10^60 ≤ log w
  qlo : 0 ≤ q
  qhi : q ≤ 0.025*w
  lower : 0.49999999995*w ≤ q+ρ+s
  upper : ρ+s ≤ 0.57452*w
  mlo : 0.465*w ≤ m
  mhi : m ≤ q+ρ+s+0.000001*w
  rhi : ρ ≤ 0.185001*w
  shi : s ≤ 0.406*w

abbrev slack (w : ℝ) := w / 10^6
abbrev freqLog (q ρ s m : ℝ) := q+ρ+s-m
abbrev mainLog (w q ρ s m : ℝ) :=
  max (s+(w-m)+2*q+4*ρ) (max (2*s+(w-m)+q+3*ρ) (2*(w-m)+ρ+freqLog q ρ s m+q))

variable {w q ρ s m a b x y : ℝ}

/-- The r*h coefficient norm is already included in pay. The extra q
is the cost of the triangle inequality applied over the auxiliary moduli. -/
theorem Domain.allQ (z : Domain w q ρ s m) :
    let H := q+ρ+s-m
    let P := 2*ρ+s+m-w
    let L := q+2*ρ
    let T := ρ+H
    let outer := 3*q+s+w-m
    let pay := outer - 2*H - 2*w + ρ+H
    let diag := pay+s+w-m
    pay = 2*q-w ∧ diag = 2*q+s-m ∧ diag ≤ -0.009*w ∧ H-ρ ≤ -0.034*w ∧
    P > 0.008*w ∧ P < L-0.002*w ∧ T < L-0.01*w ∧
    s+2*ρ+q/2-(P+T)/2 = w/2 ∧
    2*pay+s+(w-m)+2*q+4*ρ ≤ -0.168996*w ∧
    2*pay+2*s+(w-m)+q+3*ρ ≤ -0.005959*w ∧
    2*pay+2*(w-m)+T+q ≤ -0.468998*w := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_⟩ := z
  dsimp only
  repeat' apply And.intro
  all_goals linarith

theorem Domain.maximum (z : Domain w q ρ s m) :
    0 ≤ mainLog w q ρ s m ∧
    2*(2*q-w) + mainLog w q ρ s m ≤ -0.005959*w := by
  obtain ⟨e,_,_,_,_,_,_,_,u,v,t⟩ := z.allQ
  unfold mainLog freqLog
  constructor
  · apply le_trans _ (le_max_left _ _)
    linarith only [z.pos,z.qlo,z.lower,z.mhi,z.shi,z.qhi]
  rw [add_comm,← le_sub_iff_add_le]
  exact max_le (by linarith only [z.pos,u,e]) (max_le (by linarith only [v,e])
    (by linarith only [z.pos,t,e]))

theorem Domain.huge (z : Domain w q ρ s m) : 10^60 ≤ w :=
  z.large.trans (log_le_self (zero_le_one.trans z.pos))

theorem Domain.logRoom (z : Domain w q ρ s m) : 1000000 + 1000*w ≤ exp (slack w) := by
  have w0 := zero_lt_one.trans_le z.pos
  have t : 0 < slack w := by unfold slack; positivity
  have l := Real.add_one_le_exp (slack w / 2)
  have f : (slack w / 2)^2 ≤ exp (slack w) := by
    rw [← show exp (slack w/2)^2 = exp (slack w) from by
      rw [← Real.exp_nat_mul]; push_cast; ring]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [l]) 2
  have m := z.huge
  unfold slack at f
  unfold slack
  nlinarith only [m,f,mul_le_mul_of_nonneg_right m w0.le]

/-- Bound by a real exponential with a specified exponent. The quantity
being bounded is allowed to vanish. -/
structure Upper (a x : ℝ) : Prop where
  nn : 0 ≤ a
  le : a ≤ exp x

theorem Upper.widen (u : Upper a x) (h : x ≤ y) : Upper a y :=
  ⟨u.nn,u.le.trans (exp_le_exp.mpr h)⟩

theorem Upper.mul (u : Upper a x) (v : Upper b y) : Upper (a*b) (x+y) :=
  ⟨mul_nonneg u.nn v.nn, (mul_le_mul u.le v.le v.nn (exp_pos _).le).trans_eq (exp_add x y).symm⟩

theorem Upper.pow (u : Upper a x) (n : ℕ) : Upper (a^n) ((n:ℝ)*x) :=
  ⟨pow_nonneg u.nn _, (pow_le_pow_left₀ u.nn u.le _).trans_eq (exp_nat_mul _ _).symm⟩

theorem Upper.rpow (u : Upper a x) {t : ℝ} (ht : 0 ≤ t) : Upper (a^t) (x*t) :=
  ⟨Real.rpow_nonneg u.nn _, (Real.rpow_le_rpow u.nn u.le ht).trans_eq (exp_mul _ _).symm⟩

theorem Upper.sqrt (u : Upper a x) : Upper (Real.sqrt a) (x/2) := by
  rw [sqrt_eq_rpow,div_eq_mul_one_div x]
  exact u.rpow (by norm_num)

theorem Upper.div (u : Upper a x) (v : exp y ≤ b) : Upper (a/b) (x-y) := by
  refine ⟨div_nonneg u.nn ((exp_pos _).le.trans v),?_⟩
  rw [exp_sub]
  exact div_le_div₀ (exp_pos _).le u.le (exp_pos _) v

theorem Upper.maxOne (u : Upper a x) (h : 0 ≤ x) : Upper (max 1 a) x :=
  ⟨zero_le_one.trans (le_max_left _ _),max_le (one_le_exp_iff.mpr h) u.le⟩

theorem Upper.plus (u : Upper a x) (v : Upper b x) (t : 2 ≤ exp y) : Upper (a+b) (x+y) := by
  refine ⟨add_nonneg u.nn v.nn, (add_le_add u.le v.le).trans ?_⟩
  rw [exp_add, ← mul_two]
  exact mul_le_mul_of_nonneg_left t (exp_pos _).le

theorem Domain.small (z : Domain w q ρ s m) (p : 0 ≤ a) (h : a ≤ 1000000) :
    Upper a (slack w) := ⟨p,(show a ≤ 1000000 + 1000*w by linarith only [h,z.pos]).trans z.logRoom⟩

theorem Domain.log_factor (z : Domain w q ρ s m)
    (p : 1 ≤ a) (h : Upper a (20*w)) : Upper (1+log a) (slack w) := by
  have t := log_le_log (zero_lt_one.trans_le p) h.le
  rw [log_exp] at t
  exact ⟨add_nonneg zero_le_one (log_nonneg p),
    (show 1+log a ≤ 1000000 + 1000*w by linarith only [t,z.pos]).trans z.logRoom⟩

#print axioms Domain.allQ
#print axioms Domain.maximum
#print axioms Domain.logRoom
end Gap287.G41.Smooth
end
