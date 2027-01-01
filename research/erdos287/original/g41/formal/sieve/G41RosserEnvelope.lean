import G41RosserLevel
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The contracting envelope in L3. The estimates here are uniform in the
finite upper endpoint, which is sufficient after finite summation by parts. -/
noncomputable section
namespace Gap287.G41.Rosser
open Real Price MeasureTheory
set_option maxHeartbeats 2400000

def h (x : ℝ) := 3*exp (-(max 2 x)) / max 3 x

theorem hCont : Continuous h := by
  unfold h
  have u : Continuous (fun x : ℝ => exp (-(max 2 x))) :=
    Real.continuous_exp.comp (continuous_const.max continuous_id).neg
  exact (continuous_const.mul u).div
    (continuous_const.max continuous_id) (fun x => (show 0 < max (3:ℝ) x by positivity).ne')

theorem hPos (x : ℝ) : 0 < h x := by unfold h;positivity

theorem hAnti : Antitone h := by
  intro x y le
  unfold h
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (neg_le_neg (max_le_max_left _ le))) (by norm_num))
    (max_le_max_left _ le) (by positivity) (by positivity)

variable {s t r : ℝ} {up : Bool}

theorem hFirst (lo : s ≤ 2) : h s = exp (-2) := by
  rw [h,max_eq_left lo,max_eq_left (by linarith : s ≤ 3)]
  ring

theorem hMid (lo : 2 ≤ s) (hi : s ≤ 3) : h s = exp (-s) := by
  rw [h,max_eq_right lo,max_eq_left hi]
  ring

theorem hLate (lo : 3 ≤ s) : h s = 3*exp (-s)/s := by
  rw [h,max_eq_right (by linarith : 2 ≤ s),max_eq_right lo]

theorem hUpper (s : ℝ) : h s ≤ exp (-s) := by
  rw [h,div_le_iff₀ (by positivity),mul_comm (exp (-s))]
  exact mul_le_mul (le_max_left ..) (exp_le_exp.mpr (neg_le_neg (le_max_right ..)))
    (exp_pos _).le (by positivity)

theorem hOne (lo : 1 ≤ s) : h s ≤ 1 :=
  (hUpper s).trans (exp_le_one_iff.mpr (by linarith))

theorem expHi : exp 1 < 11/4 := by linarith only [exp_one_lt_d9]

theorem expLo : 1/8 < exp (-2) := by
  have b : exp 2 < 8 := by
    rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
    nlinarith only [expHi,exp_pos 1]
  rw [exp_neg,← one_div]
  exact one_div_lt_one_div_of_lt (exp_pos _) b

private lemma negativeExp : Continuous (fun x : ℝ => exp (-x)) :=
  Real.continuous_exp.comp continuous_id.neg

theorem expIntegral (a b : ℝ) : (∫ x in a..b, exp (-x)) = exp (-a)-exp (-b) := by
  have d (x : ℝ) : HasDerivAt (fun y => -exp (-y)) (exp (-x)) x := by
    have f : HasDerivAt (fun y : ℝ => exp (-y)) (exp (-x)*(-1)) x := (hasDerivAt_id' x).neg.exp
    apply f.neg.congr_deriv
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x)
    (negativeExp.intervalIntegrable _ _)]
  ring

theorem integralUpper (le : s ≤ t) : (∫ x in s..t, h x) ≤ exp (-s)-exp (-t) := by
  rw [← expIntegral]
  exact intervalIntegral.integral_mono_on le (hCont.intervalIntegrable _ _)
    (negativeExp.intervalIntegrable _ _) (fun x _ => hUpper x)

theorem integralTail (lo : 2 ≤ t) :
    (∫ x in (2:ℝ)..t, h x) ≤ exp (-2) - exp (-4)/4 := by
  rcases le_total t 4 with le|le
  · have e := exp_le_exp.mpr (neg_le_neg le)
    linarith only [integralUpper lo,e,exp_pos (-4)]
  have cmp : (∫ x in (4:ℝ)..t, h x) ≤ ∫ x in (4:ℝ)..t, (3/4:ℝ)*exp (-x) := by
    apply intervalIntegral.integral_mono_on le (hCont.intervalIntegrable _ _)
      ((continuous_const.mul negativeExp).intervalIntegrable _ _)
    intro x hx
    rw [hLate (by linarith [hx.1]),div_le_iff₀ (by linarith [hx.1])]
    change 3*exp (-x) ≤ 3/4*exp (-x)*x
    linarith only [mul_le_mul_of_nonneg_left hx.1 (exp_pos (-x)).le]
  rw [intervalIntegral.integral_const_mul,expIntegral] at cmp
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hCont.intervalIntegrable 2 4) (hCont.intervalIntegrable 4 t)]
  linarith only [cmp,integralUpper (by norm_num : (2:ℝ) ≤ 4),exp_pos (-t)]

theorem saving : 0.02*exp (-2) ≤ exp (-4)/4 := by
  have h := mul_le_mul_of_nonneg_left expLo.le (exp_pos (-2)).le
  rw [← exp_add,show (-2:ℝ)+ -2 = -4 by norm_num] at h
  linarith only [h,exp_pos (-2)]

theorem expBase (lo : 2 ≤ s) :
    (4-s)*exp (-2) ≤ s*exp (-s) := by
  let f := fun x : ℝ => x*exp (-x)+(x-4)*exp (-2)
  have d (x : ℝ) : HasDerivAt f (exp (-2)-(x-1)*exp (-x)) x := by
    apply (((hasDerivAt_id' x).mul (hasDerivAt_id' x).neg.exp).add
      (((hasDerivAt_id' x).sub_const 4).mul_const (exp (-2)))).congr_deriv
    simp only [Pi.neg_apply]
    ring
  rcases lo.eq_or_lt with e|lt
  · subst s
    norm_num
  obtain ⟨x,hx,eq⟩ := exists_hasDerivAt_eq_slope f
    (fun y => exp (-2)-(y-1)*exp (-y)) lt
    (fun y _ => (d y).continuousAt.continuousWithinAt) (fun y _ => d y)
  have cmp := mul_le_mul_of_nonneg_right (add_one_le_exp (x-2)) (exp_pos (-x)).le
  rw [← exp_add,show x-2+ -x = -2 by ring] at cmp
  have pos : 0 ≤ exp (-2)-(x-1)*exp (-x) := by linarith only [cmp]
  rw [eq] at pos
  have step := (le_div_iff₀ (sub_pos.mpr lt)).mp pos
  unfold f at step
  linarith only [step]

theorem denominatorLow (lo : 1 ≤ s) (hi : s ≤ 3) : exp (-2) ≤ s*h s := by
  rcases le_total s 2 with l|l
  · rw [hFirst l]
    exact le_mul_of_one_le_left (exp_pos _).le lo
  rw [hMid l hi]
  exact (le_mul_of_one_le_left (exp_pos _).le (by linarith : 1 ≤ 4-s)).trans (expBase l)

theorem lateIntegral (lo : 3 ≤ s) (le : s-1 ≤ t) :
    (∫ x in s-1..t, h x) ≤ 0.99*s*h s := by
  have pos : 0 < s := by linarith
  have a := integralUpper le
  rw [show -(s-1) = 1+ -s by ring,exp_add] at a
  rw [hLate lo,mul_assoc,mul_div_cancel₀ _ pos.ne']
  linarith only [a,mul_lt_mul_of_pos_right expHi (exp_pos (-s)),exp_pos (-t),exp_pos (-s)]

theorem earlyIntegral (lo : 2 ≤ s) (hi : s ≤ 3) (le : s-1 ≤ t) :
    (∫ x in s-1..t, h x) ≤ 0.99*s*h s := by
  have h2 : s-1 ≤ 2 := by linarith
  have first {u : ℝ} (l : s-1 ≤ u) (u2 : u ≤ 2) :
      (∫ x in s-1..u, h x) = (u-(s-1))*exp (-2) := by
    rw [← smul_eq_mul,← intervalIntegral.integral_const]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le l] at hx
    exact hFirst (hx.2.trans u2)
  rw [hMid lo hi]
  have base := expBase lo
  have pays : 0.01*(4-s)*exp (-2) ≤ exp (-4)/4 := by
    linarith only [saving,mul_le_mul_of_nonneg_right lo (exp_pos (-2)).le]
  rcases le_total t 2 with e|e
  · rw [first le e]
    linarith only [base,mul_le_mul_of_nonneg_right e (exp_pos (-2)).le,
      mul_le_mul_of_nonneg_right lo (exp_pos (-2)).le,exp_pos (-2)]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hCont.intervalIntegrable (s-1) 2) (hCont.intervalIntegrable 2 t),first h2 le_rfl]
  linarith only [base,pays,integralTail e]

theorem L3integral (dom : cutoff up ≤ s) (le : radius up s-1 ≤ t) :
    (∫ x in radius up s-1..t, h x) ≤ 0.99*s*h s := by
  rcases le_total 3 s with u|u
  · have e : radius up s = s := by cases up <;> simp [radius,max_eq_right u]
    rw [e] at le ⊢
    exact lateIntegral u le
  cases up
  · exact earlyIntegral dom u le
  rw [radius,if_pos rfl,max_eq_left u,show (3:ℝ)-1 = 2 by norm_num] at le ⊢
  linarith only [integralTail le,saving,denominatorLow dom u,exp_pos (-2)]

theorem latePoint (lo : 3 ≤ s) : h (s-1) ≤ 4*h s := by
  have sp : 0 < s := by linarith
  have m : 0 < max (3:ℝ) (s-1) := by positivity
  have q : 3*s ≤ 4*max (3:ℝ) (s-1) := by
    linarith only [le_max_left (3:ℝ) (s-1),le_max_right (3:ℝ) (s-1)]
  rw [hLate lo,h,max_eq_right (show 2 ≤ s-1 by linarith),
    show -(s-1) = 1+ -s by ring,exp_add,← mul_div_assoc,div_le_div_iff₀ m sp]
  have e := mul_le_mul_of_nonneg_right expHi.le sp.le
  have t : exp 1*s ≤ 4*max (3:ℝ) (s-1) := by linarith only [q,e,sp]
  linarith only [mul_le_mul_of_nonneg_right t (exp_pos (-s)).le]

theorem L3point (dom : cutoff up ≤ s) :
    radius up s * h (radius up s-1) ≤ 4*s*h s := by
  rcases (radiusFacts dom).2.2.2 with e|⟨rfl,hi,e⟩
  · rw [e]
    have lo := (radiusFacts dom).1
    rcases le_total 3 s with l|l
    · linarith only [mul_le_mul_of_nonneg_left (latePoint l) (show 0 ≤ s by linarith)]
    rw [hFirst (by linarith : s-1 ≤ 2)]
    linarith only [denominatorLow lo l,mul_le_mul_of_nonneg_right l (exp_pos (-2)).le,
      exp_pos (-2)]
  rw [e,hFirst (by norm_num : (3:ℝ)-1 ≤ 2)]
  linarith only [denominatorLow dom hi,exp_pos (-2)]

#print axioms hCont
#print axioms hPos
#print axioms hAnti
#print axioms hFirst
#print axioms hMid
#print axioms hLate
#print axioms hUpper
#print axioms hOne
#print axioms expHi
#print axioms expLo
#print axioms expIntegral
#print axioms integralUpper
#print axioms integralTail
#print axioms saving
#print axioms expBase
#print axioms denominatorLow
#print axioms lateIntegral
#print axioms earlyIntegral
#print axioms L3integral
#print axioms latePoint
#print axioms L3point
end Gap287.G41.Rosser
