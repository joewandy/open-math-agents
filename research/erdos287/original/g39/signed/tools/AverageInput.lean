import KimGap
import SignedInput
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.CProfile.OppositeRaw
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.CProfile.FullSource

/- No assumption about the size of the original prime problem or about the
   structure of its coefficients is used here. -/
namespace Gap287.Signed
noncomputable section
open Erdos287 Erdos287.PairPrimeMoment Erdos287.DIBilinear Erdos287.DIAverage Erdos287.DIMellin
open Erdos287.ClassicalDI.CorrectedBound
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

theorem averaged_source (ks : KimSarnak) {U V D C P Q Y F : ℝ}
    (hU : 1 < U) (hV : 1 ≤ V) (hD : 0 < D) (hC : 0 < C)
    (hP : 1 ≤ P) (hQ : 0 < Q) (hY : 100 * Real.exp 6 ≤ Y)
    (hscale : Y = V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * Q)))
    (hPL : P ≤ (U * V) ^ (375 / 512 : ℝ))
    (neg opp : Bool) (B : coprimeDyadicPairs U V → ℕ → ℂ) (hF : 1 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) :
    ‖typeISecondCFullSwitch D C P Q neg opp B‖ ≤
      Real.exp 4200000 * blockCoefficient U V P Q Y D
        (naturalSourceGain 0 (2 * V * C / D) P) (columnEnergy Q B)
        (Real.sqrt F * averagedLevelGain (U * V) V (C / (2 * Real.pi))) := by
  have hV0 := zero_lt_one.trans_le hV
  have hP0 := zero_lt_one.trans_le hP
  have hp : 0 < 2 * V * C / D := by positivity
  have hs : Y = (C / (2 * Real.pi)) * V * Real.sqrt U / Real.sqrt (P * Q) := by
    rw [hscale]
    field_simp
  cases opp
  · change ‖typeISecondCSameSignFullSource D C P Q neg B‖ ≤ _
    rw [typeISecondCSameSignFullSource_eq_integral hU hV0 hD hC hP0 hQ hY hscale]
    exact (typeISecondCSameSign_mellin_bound (C := C) hU hV hD.le hP hQ hp hY neg B hPL hs
      (fun _ _ _ => radial_gap ks _ _ _ _) (fun _ _ _ => radial_gap ks _ _ _ _) hF hdiv).2
  · change ‖typeISecondCOppositeFullSource D C P Q neg B‖ ≤ _
    rw [typeISecondCOppositeFullSource_eq_raw hU hV0 hC hP0 hQ hY hscale,
      typeISecondCOppositeRawSource_eq_integral hU hV0 hD hC hP0 hQ hY hscale]
    exact (typeISecondCOpposite_mellin_bound (C := C) hU hV hD.le hP hQ hp hY neg B hPL hs
      (fun _ _ _ => radial_gap ks _ _ _ _) (fun _ _ _ => radial_gap ks _ _ _ _) hF hdiv).2

/-- Arbitrary complex coefficient table in the signed physical estimate.
    The argument ks refers only to the positive eigenvalues of actual smooth
    automorphic eigenfunctions on the upper half plane. -/
theorem averaged_estimate (ks : KimSarnak) {U V D C P T Y F : ℝ}
    (hU : 1 < U) (hV : 1 ≤ V) (hD : 0 < D) (hC : 0 < C)
    (hP : 1 ≤ P) (hT : 0 < T) (hY : 100 * Real.exp 6 ≤ Y)
    (hscale : Y = V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * T)))
    (hPL : P ≤ (U * V) ^ (375 / 512 : ℝ))
    (negH negW : Bool) (B : ℕ → ℕ → ℤ → ℂ) (hF : 1 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) :
    ‖block D C P T U V negH negW B‖ ≤
      Real.exp 4200000 * ((1 + Real.log (2 * Y)) * (1 + Real.log (2 * (U * V))) *
        min 1 ((2 * V * C / D / P) ^ 2) * D * U * Real.sqrt (V * P) *
        Real.sqrt ((1 + P / (U * V)) * (1 + T / (U * V))) *
        Real.sqrt (∑ u ∈ posWin U, ∑ v ∈ posWin V, ∑ w ∈ (win T).image (signed negW),
          ‖B u v w‖ ^ 2) *
        (Real.sqrt F * max 1 (((C / (2 * Real.pi)) ^ 2 * V /
          (U * V) ^ (31 / 16 : ℝ)) ^ (7 / 64 : ℝ)))) := by
  rw [block_eq, sharedShort_joint_signed_dictionary]
  apply (averaged_source ks hU hV hD hC hP hT hY hscale hPL negH
    (Bool.xor negH negW) _ hF hdiv).trans
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have hb := typeISecondDI_blockCoefficient_mono (P := P) (Q := T) (D := D)
    hU hV (typeISecondCSource_window_one hY) hD.le
    (naturalSourceGain_nonneg 0 (2 * V * C / D) P)
    (mul_nonneg (Real.sqrt_nonneg F) (averagedLevelGain_nonneg (U * V) V (C / (2 * Real.pi))))
    (jointSignedCoefficient_energy_le U V T negW B)
  have hc : naturalSourceGain 0 (2 * V * C / D) P = min 1 ((2 * V * C / D / P) ^ 2) := by
    simp [naturalSourceGain]
  exact hb.trans (le_of_eq (by rw [hc]; rfl))

#print axioms averaged_source
#print axioms averaged_estimate
end
end Gap287.Signed
