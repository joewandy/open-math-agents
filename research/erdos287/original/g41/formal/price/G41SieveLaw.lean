import G41Knots
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Shape of the signed curves from the defining integral equations.
The gap argument takes a minimum on the entire compact interval. -/
noncomputable section
namespace Gap287.G41.Price
open Real Set MeasureTheory
set_option maxHeartbeats 3500000

/-- Normalization on [1,10]. We use continuous extensions and take the
lower curve zero also on [0,1] to write the upper delay on [1,2]. -/
structure SieveLaw (C : Curves) : Prop where
  uc : Continuous C.U
  lc : Continuous C.L
  upper : ∀ x, 1 ≤ x → x ≤ 2 → x*C.U x = 2
  lower : ∀ x, 0 ≤ x → x ≤ 2 → C.L x = 0
  first : ∀ x y, 2 ≤ x → x ≤ y → y ≤ 10 →
    y*C.U y - x*C.U x = ∫ t in x-1..y-1, C.L t
  second : ∀ x y, 2 ≤ x → x ≤ y → y ≤ 10 →
    y*C.L y - x*C.L x = ∫ t in x-1..y-1, C.U t

variable {C : Curves}

theorem curveCont (d : SieveLaw C) (p : Bool) : Continuous (C.f p) := by
  cases p
  · exact d.lc.neg
  · exact d.uc

private lemma early (d : SieveLaw C) {x y : ℝ} (xl : 1 ≤ x) (le : x ≤ y) (yh : y ≤ 2) :
    (∫ t in x-1..y-1, C.L t) = 0 := by
  have eq : (∫ t in x-1..y-1, C.L t) = ∫ _ in x-1..y-1, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by linarith : x-1 ≤ y-1)] at ht
    exact d.lower t (by linarith [ht.1]) (by linarith [ht.2])
  rw [eq]
  simp

theorem delay (d : SieveLaw C) (p : Bool) {x y : ℝ}
    (xl : cutoff p ≤ x) (le : x ≤ y) (yh : y ≤ 10) :
    y*C.f p y - x*C.f p x = -(∫ t in x-1..y-1, C.f (!p) t) := by
  cases p with
  | false =>
    change 2 ≤ x at xl
    change y*(-C.L y) - x*(-C.L x) = -(∫ t in x-1..y-1, C.U t)
    linarith only [d.second x y xl le yh]
  | true =>
    change 1 ≤ x at xl
    change y*C.U y - x*C.U x = -(∫ t in x-1..y-1, -C.L t)
    rw [intervalIntegral.integral_neg,neg_neg]
    rcases le_total 2 x with l|l
    · exact d.first x y l le yh
    rcases le_total y 2 with u|u
    · rw [early d xl le u,d.upper x xl l,d.upper y (xl.trans le) u,sub_self]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (d.lc.intervalIntegrable (x-1) (2-1)) (d.lc.intervalIntegrable _ (y-1)),
      early d xl l le_rfl,zero_add,← d.first 2 y le_rfl u yh,
      d.upper x xl l,d.upper 2 (by norm_num) le_rfl]

private def gap (C : Curves) (x : ℝ) := C.U x - C.L x
private def G (C : Curves) (x : ℝ) := x*gap C x
private def integral (f : ℝ → ℝ) (s : ℝ) := ∫ x in 1..s, f x
private def J (C : Curves) (s : ℝ) := 2 - integral (gap C) (s-1)
private def diff (C : Curves) (s : ℝ) :=
  (s-1)*J C s + integral (G C) (s-1) - integral (G C) s

private lemma cGap (d : SieveLaw C) : Continuous (gap C) := d.uc.sub d.lc
private lemma cG (d : SieveLaw C) : Continuous (G C) := continuous_id.mul (cGap d)

private lemma base (d : SieveLaw C) {x : ℝ} (xl : 1 ≤ x) (xh : x ≤ 2) :
    G C x = 2 := by
  rw [G,gap,d.lower x (by linarith) xh,sub_zero,d.upper x xl xh]

private lemma next (d : SieveLaw C) {s : ℝ} (sl : 2 ≤ s) (sh : s ≤ 10) :
    J C s = G C s := by
  have a := d.first 2 s le_rfl sl sh
  have b := d.second 2 s le_rfl sl sh
  rw [d.upper 2 (by norm_num) le_rfl,show (2:ℝ)-1 = 1 by norm_num] at a
  rw [d.lower 2 (by norm_num) le_rfl,show (2:ℝ)-1 = 1 by norm_num] at b
  unfold J G integral gap
  rw [intervalIntegral.integral_sub (d.uc.intervalIntegrable _ _) (d.lc.intervalIntegrable _ _)]
  linarith only [a,b]

private lemma primitive {f : ℝ → ℝ} (c : Continuous f) (s : ℝ) :
    HasDerivAt (integral f) (f s) s := by
  exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
    c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt

private lemma derivative (d : SieveLaw C) (s : ℝ) :
    HasDerivAt (diff C) (J C s-G C s) s := by
  have h := (hasDerivAt_id' s).sub_const 1
  have j := ((primitive (cGap d) (s-1)).comp s h).const_sub 2
  have g := (primitive (cG d) (s-1)).comp s h
  apply (((h.mul j).add g).sub (primitive (cG d) s)).congr_deriv
  simp only [Function.comp_apply]
  unfold J G
  ring

private lemma anchor (d : SieveLaw C) : diff C 2 = 0 := by
  have h : integral (G C) 2 = ∫ _ in (1:ℝ)..2, (2:ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)] at ht
    exact base d ht.1 ht.2
  rw [diff,h,show (2:ℝ)-1 = 1 by norm_num]
  norm_num [J,integral]

theorem gapIdentity (d : SieveLaw C) (s : ℝ) (sl : 2 ≤ s) (sh : s ≤ 10) :
    (s-1)*(s*(C.U s-C.L s)) = ∫ t in s-1..s, t*(C.U t-C.L t) := by
  have hd : diff C s = 0 := by
    rcases sl.eq_or_lt with rfl|lt
    · exact anchor d
    obtain ⟨x,hx,h⟩ := exists_hasDerivAt_eq_slope (diff C) (fun y => J C y-G C y) lt
      (fun y _ => (derivative d y).continuousAt.continuousWithinAt) (fun y _ => derivative d y)
    rw [next d hx.1.le (hx.2.le.trans sh),sub_self,anchor d,sub_zero] at h
    exact (div_eq_zero_iff.mp h.symm).resolve_right (by linarith)
  have adj := intervalIntegral.integral_add_adjacent_intervals
    ((cG d).intervalIntegrable (μ := MeasureTheory.volume) 1 (s-1)) ((cG d).intervalIntegrable _ s)
  rw [diff,next d sl sh] at hd
  unfold integral at hd
  change (s-1)*G C s = ∫ t in s-1..s, G C t
  linarith only [adj,hd]

theorem gapNonneg (d : SieveLaw C) (s : ℝ) (sl : 1 ≤ s) (sh : s ≤ 10) :
    C.L s ≤ C.U s := by
  obtain ⟨x,hx,hx'⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by norm_num : (1:ℝ) ≤ 10)) (cG d).continuousOn
  have minimum : 0 ≤ G C x := by
    rcases le_or_gt x 2 with xh|xl
    · rw [base d hx.1 xh]
      norm_num
    have l : (∫ _ in x-1..x, G C x) ≤ ∫ t in x-1..x, G C t := by
      apply intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        ((cG d).intervalIntegrable _ _)
      intro t ht
      exact hx' (show t ∈ Icc (1:ℝ) 10 from ⟨by linarith [ht.1], ht.2.trans hx.2⟩)
    rw [intervalIntegral.integral_const,smul_eq_mul,show x-(x-1)=1 by ring,one_mul] at l
    have g : (x-1)*G C x = ∫ t in x-1..x, G C t := gapIdentity d x xl.le hx.2
    rw [← g] at l
    apply nonneg_of_mul_nonneg_right _ (show 0 < x-2 by linarith)
    linarith only [l]
  have h : 0 ≤ G C s := minimum.trans (hx' (show s ∈ Icc (1:ℝ) 10 from ⟨sl,sh⟩))
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (by linarith : 0 < s))

#print axioms curveCont
#print axioms delay
#print axioms gapIdentity
#print axioms gapNonneg
end Gap287.G41.Price
