import G41RosserBound
import G41RosserShape

/-! Derive the finite L4 inequalities, monotonicity and exponential bounds
from the global delays and a single normalization at infinity. -/
noncomputable section
namespace Gap287.G41.Rosser
open Real Set Price MeasureTheory Filter
open scoped Topology
set_option maxHeartbeats 2600000

structure Normalized (C : Curves) (c : ℝ) : Prop extends GlobalLaw C where
  cp : 0 < c
  limit : Tendsto (fun x => c*C.U x) atTop (𝓝 1)

def comparison (C : Curves) (c : ℝ) (up : Bool) (x : ℝ) :=
  c*C.f up x + if up then -1 else 1

variable {C : Curves} {x y c : ℝ} {up : Bool}

theorem GlobalLaw.four (e : GlobalLaw C) : 4*C.L 4 = 2*log 3 := by
  have d := e.lower 2 4 le_rfl (by norm_num)
  rw [e.chart.lower 2 (by norm_num) le_rfl,mul_zero,sub_zero,
    show (2:ℝ)-1 = 1 by norm_num,show (4:ℝ)-1 = 3 by norm_num] at d
  have j : (∫ z in (1:ℝ)..3, C.U z) = ∫ z in (1:ℝ)..3, 2*z⁻¹ := by
    apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 3)] at hz
    have pos := zero_lt_one.trans_le hz.1
    change C.U z = 2 * z⁻¹
    rw [← div_eq_mul_inv,eq_div_iff pos.ne',mul_comm,e.flat hz.1 hz.2]
  rw [d,j,intervalIntegral.integral_const_mul,integral_inv_of_pos (by norm_num) (by norm_num)]
  norm_num

theorem Normalized.scale (e : Normalized C c) : c ≤ 2 := by
  have hi := (e.balance e.cp e.limit (by norm_num : (1:ℝ) ≤ 4)).1
  have step : 1 < log 3 := (lt_log_iff_exp_lt (by norm_num)).mpr (by linarith only [expHi])
  have lo : 0.5 < C.L 4 := by linarith only [e.four,step]
  linarith only [hi,mul_lt_mul_of_pos_left lo e.cp]

theorem Normalized.bracket (e : Normalized C c) (up : Bool) (l : 1 ≤ x) :
    0 ≤ comparison C c up x ∧ comparison C c up x ≤ c*spread C x := by
  obtain ⟨a,b⟩ := e.balance e.cp e.limit l
  cases up <;> simp only [comparison,spread,Curves.f,Bool.false_eq_true,if_false,if_true] <;>
    constructor <;> linarith only [a,b]

theorem Normalized.decay (e : Normalized C c) (up : Bool) (lo : 1 ≤ x) :
    comparison C c up x ≤ 2000*h x := by
  apply (e.bracket up lo).2.trans
  have xp := zero_lt_one.trans_le lo
  apply le_of_mul_le_mul_left _ xp
  rw [mul_left_comm x c,← G]
  rcases le_total x 3 with small|large
  · linarith only [e.scale,mul_le_mul_of_nonneg_left (e.leTwo lo) e.cp.le,
      denominatorLow lo small,expLo]
  rw [hLate large,mul_left_comm x 2000,mul_div_cancel₀ _ xp.ne']
  linarith only [mul_le_mul_of_nonneg_left (e.exponential lo) e.cp.le,
    mul_le_mul_of_nonneg_right e.scale (exp_pos (-x)).le,exp_pos (-x)]

theorem comparisonCont (e : GlobalLaw C) (c : ℝ) (up : Bool) :
    Continuous (comparison C c up) :=
  (continuous_const.mul (curveCont e.chart up)).add continuous_const

theorem GlobalLaw.increment (e : GlobalLaw C) (c : ℝ) (up : Bool) {r T : ℝ}
    (lo : 2 ≤ r) (u : r-1 ≤ T) :
    (∫ x in r-1..T, comparison C c (!up) x) =
      r*comparison C c up r - (T+1)*comparison C c up (T+1) := by
  have shift := e.shift up lo (show r ≤ T+1 by linarith)
  rw [show T+1-1=T by ring] at shift
  have sign : (if (!up) then (-1:ℝ) else 1) = -(if up then -1 else 1) := by
    cases up <;> norm_num
  unfold comparison
  rw [intervalIntegral.integral_add (((curveCont e.chart (!up)).intervalIntegrable _ _).const_mul c)
      intervalIntegrable_const,intervalIntegral.integral_const_mul,intervalIntegral.integral_const,
      smul_eq_mul,sign]
  linarith only [congrArg (fun z => c*z) shift]

theorem GlobalLaw.startDrift (e : GlobalLaw C) (c : ℝ) (dom : cutoff up ≤ x) :
    radius up x * comparison C c up (radius up x) =
      x*comparison C c up x - (radius up x-x) := by
  rcases (radiusFacts dom).2.2.2 with h|⟨rfl,t,h⟩
  · rw [h,sub_self,sub_zero]
  rw [h]
  change 3 * (c*C.U 3 + -1) = x*(c*C.U x + -1) - (3-x)
  linarith only [congrArg (fun z => c*z) (e.flat dom t),
    congrArg (fun z => c*z) (e.flat (by norm_num : (1:ℝ) ≤ 3) le_rfl)]

theorem Normalized.profile (e : Normalized C c) : Profile (comparison C c) := by
  refine ⟨comparisonCont e.toGlobalLaw c,?_,?_,?_⟩
  · intro p x hx y _ le
    have l : 1 ≤ x := (radiusFacts (up := p) hx).1
    exact add_le_add (mul_le_mul_of_nonneg_left (e.anti p l le) e.cp.le) le_rfl
  · intro p s dom
    exact ⟨(e.bracket p (radiusFacts dom).1).1,e.decay p (radiusFacts dom).1⟩
  intro p s T dom lo
  have r2 : 2 ≤ radius p s := by
    linarith only [(radiusFacts dom).2.2.1,(radiusFacts (watch dom)).1]
  have t1 : 1 ≤ T+1 := by linarith
  rw [e.increment c p r2 lo,e.startDrift c dom]
  exact sub_le_self _ (mul_nonneg (zero_le_one.trans t1) (e.bracket p t1).1)

#print axioms GlobalLaw.four
#print axioms Normalized.scale
#print axioms Normalized.bracket
#print axioms Normalized.decay
#print axioms comparisonCont
#print axioms GlobalLaw.increment
#print axioms GlobalLaw.startDrift
#print axioms Normalized.profile
end Gap287.G41.Rosser
