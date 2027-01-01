import G41ClassicalPayment
import Erdos287.ClassicalDI.CorrectedBound.ClassicalSource

/-! Integrating both signs all the way to the untruncated full switch. -/

noncomputable section
namespace Gap287.G41.ClassicalTransfer

open Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound
open MeasureTheory PairPrimeMoment DIAverage DIMellin BesselTransform

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

def signedPrice (U V D C P Q Y R F E H : ℝ) (opp : Bool) :=
  if opp then Real.pi / 2 * payment U V D C P Q Y R F E H
  else holomorphicSourceBudget U V P Q D E + payment U V D C P Q Y R F E H

lemma holo_mono {U V D P Q A E : ℝ} (hU : 0 < U) (hD : 0 ≤ D) (hA : A ≤ E) :
    holomorphicSourceBudget U V P Q D A ≤ holomorphicSourceBudget U V P Q D E := by
  unfold holomorphicSourceBudget
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hA) (by positivity)

lemma stretch_three (ξ : ℂ) : 1 ≤ 4 * stretch ξ ^ 3 :=
  one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (stretch_one ξ))

theorem full_switch {U V D C P Q Y R F E H : ℝ}
    (hU : 1 < U) (hV : 1 ≤ V) (hD : 0 < D) (hC : 0 < C)
    (hP : 1 ≤ P) (hQ : 0 < Q) (hY : 100 * Real.exp 6 ≤ Y)
    (hscale : Y = V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * Q)))
    (hW : 1 ≤ U * V / Q * R) (hF : 1 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F)
    (neg opp : Bool) (B : coprimeDyadicPairs U V → ℕ → ℂ)
    (hE : columnEnergy Q B ≤ E) (hH : 0 ≤ H) (ht : TraceControl Q (U * V / Q * R) H B) :
    ‖typeISecondCFullSwitch D C P Q neg opp B‖ ≤
      fixedSourceCost 0 (2 * V * C / D) P * signedPrice U V D C P Q Y R F E H opp := by
  have hU0 := zero_lt_one.trans hU
  have hV0 := zero_lt_one.trans_le hV
  have hP0 := zero_lt_one.trans_le hP
  have hL := one_le_mul_of_one_le_of_one_le hU.le hV
  have hP₀ : 0 < 2 * V * C / D := by positivity
  have hZ : 0 < (U * V) ^ 2 / P := by positivity
  have hY1 := typeISecondCSource_window_one hY
  have hpay : 0 ≤ payment U V D C P Q Y R F E H := payment_nonneg hY1
  have hholo : 0 ≤ holomorphicSourceBudget U V P Q D E := by
    unfold holomorphicSourceBudget
    positivity
  let d := fun ξ : ℂ => sourceDerivative P (2 * V * C / D) hY neg ξ
  have hd (ξ) : 0 ≤ d ξ := derivativeBudget_nonneg _
  have hsp (ξ : ℂ) := spectral_payment (D := D)
    hU0 hV0 hL hP hQ hY1 hscale hW hF hH (hd ξ) B hE ht ξ
  cases opp
  · change ‖typeISecondCSameSignFullSource D C P Q neg B‖ ≤ _
    rw [typeISecondCSameSignFullSource_eq_integral hU hV0 hD hC hP0 hQ hY hscale]
    refine (weighted_integral hP0 hP₀ hY (add_nonneg hholo hpay) neg
      (typeISecondCSameSignIntegrand_continuous hU hV0 D C P _ Q Y hY neg B) ?_).2
    intro ξ
    apply (same_sign (C := C) (P₀ := 2 * V * C / D) hU hV0 hD.le hP0 hQ hY hZ hW neg B
      (zero_le_one.trans hF) hdiv ξ).trans
    rw [mul_add _ (holomorphicSourceBudget U V P Q D E)]
    refine add_le_add ?_ (hsp ξ)
    exact (mul_le_mul_of_nonneg_left (holo_mono hU0 hD.le hE) (hd ξ)).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (hd ξ) (stretch_three ξ)) hholo)
  · change ‖typeISecondCOppositeFullSource D C P Q neg B‖ ≤ _
    rw [typeISecondCOppositeFullSource_eq_raw hU hV0 hC hP0 hQ hY hscale,
      typeISecondCOppositeRawSource_eq_integral hU hV0 hD hC hP0 hQ hY hscale]
    have hpi : 0 ≤ Real.pi / 2 := by positivity
    refine (weighted_integral hP0 hP₀ hY (mul_nonneg hpi hpay) neg
      (typeISecondCOppositeIntegrand_continuous hU hV0 D C P _ Q Y hY neg B) ?_).2
    intro ξ
    apply (opposite (C := C) (P₀ := 2 * V * C / D) hU hV0 hD.le hP0 hQ hY hZ hW neg B
      (zero_le_one.trans hF) hdiv ξ).trans
    exact (mul_le_mul_of_nonneg_left (hsp ξ) hpi).trans_eq (mul_left_comm _ _ _)

#print axioms full_switch
end Gap287.G41.ClassicalTransfer
