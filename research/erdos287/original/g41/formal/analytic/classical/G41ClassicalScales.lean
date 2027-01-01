import G41ClassicalHeights
import Erdos287.ClassicalDI.CorrectedBound.AverageInput
import Erdos287.ClassicalDI.IntervalMean.InitialEstimate

/-! A first-column estimate on either side of P = U V. The initial
estimate is used at the unchanged height, raised to one when necessary. -/

noncomputable section
namespace Gap287.G41.ClassicalTransfer

open Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound
open IntervalMean

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

def initialPrice (L P : ℝ) : ℝ :=
  initialConstant * (8 * L * max P (L ^ 2)) ^ epsilon * P * (5 * L + P)

def firstPrice (L P F : ℝ) : ℝ :=
  if P ≤ L then (averagedMassConstant * F * L ^ (5 * d)) * L * P
  else 8 * Real.exp 301000 * (L + P) * P + 3 * F * initialPrice L P

lemma interval_overrun {L K P : ℝ} (hL : 1 ≤ L) (hK : 1 ≤ K) (hk : K ≤ 4 * L)
    (hLP : L ≤ P) (hz : 0 < L ^ 2 / P) :
    intervalSup K (L ^ 2 / P) P hz ≤ initialPrice L P := by
  have hP := hL.trans hLP
  have hL0 := zero_lt_one.trans_le hL
  have hK0 := zero_lt_one.trans_le hK
  have hP0 := zero_lt_one.trans_le hP
  let Y := max 1 (L ^ 2 / P)
  have hY : 1 ≤ Y := le_max_left _ _
  have hY0 := zero_lt_one.trans_le hY
  have hYL : Y ≤ L := max_le hL ((div_le_iff₀ hP0).mpr (by nlinarith))
  have hPY : P * Y = max P (L ^ 2) := by
    rw [show Y = max 1 (L ^ 2 / P) from rfl, mul_max_of_nonneg _ _ hP0.le, mul_one,
      mul_div_cancel₀ _ hP0.ne']
  have hbase : 2 * K * P * Y ≤ 8 * L * max P (L ^ 2) := by
    rw [mul_assoc (2 * K), hPY]
    exact mul_le_mul_of_nonneg_right (by linarith) (hP0.le.trans (le_max_left _ _))
  have hpow := Real.rpow_le_rpow (by positivity) hbase epsilon_pos.le
  have hc := initialConstant_pos
  apply (intervalSup_mono_height K hz hY0 hP0 (le_max_right _ _)).trans
  apply (interval_initial_bound hK hP hY).trans
  unfold initialPrice
  exact mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow hc.le) hP0.le) (by linarith) (by positivity) (by positivity)

theorem first_price {U V P F : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hL : 1 ≤ U * V) (hP : 1 ≤ P)
    (hF : 1 ≤ F) (hZ : 0 < (U * V) ^ 2 / P) :
    firstMassBudget U V P ((U * V) ^ 2 / P) F hZ ≤ firstPrice (U * V) P F := by
  unfold firstPrice
  split_ifs with hPL
  · exact averaged_firstMassBudget_factored hU hV hL hP hPL hF hZ
  have hLP := (lt_of_not_ge hPL).le
  have h₁ := interval_overrun hL hL (by linarith) hLP hZ
  have h₂ := interval_overrun hL (K := 2 * (U * V)) (by linarith) (by linarith) hLP hZ
  have h₄ := interval_overrun hL (K := 4 * (U * V)) (by linarith) le_rfl hLP hZ
  have hh := mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁ h₂) h₄)
    (zero_le_one.trans hF)
  unfold firstMassBudget
  apply (add_le_add le_rfl hh).trans_eq
  field_simp
  ring

theorem gain_scale {U V P Q C R Y : ℝ} (hU : 0 < U) (hV : 0 < V)
    (hP : 0 < P) (hQ : 0 < Q) (hR : 0 < R)
    (hscale : Y = C * V * Real.sqrt U / Real.sqrt (P * Q)) :
    gain Y ((U * V) ^ 2 / P) (U * V / Q * R) =
      (max 1 (C ^ 2 * V / ((U * V) ^ 2 * R))) ^ (1 / 4 : ℝ) := by
  have hratio : Y ^ 2 / ((U * V) ^ 2 / P * (U * V / Q * R)) =
      C ^ 2 * V / ((U * V) ^ 2 * R) := by
    rw [hscale, div_pow, mul_pow, Real.sq_sqrt hU.le, Real.sq_sqrt (mul_pos hP hQ).le]
    field_simp
  rw [gain, hratio]

#print axioms first_price
#print axioms gain_scale

end Gap287.G41.ClassicalTransfer
