import G41ClassicalSource
import G41ClassicalFourier
import G41ClassicalScales
import G41ClassicalKernel

/-! Separate the arithmetic hypothesis from the two spectral estimates.
At the fixed second-column height no bound on a trace is required. -/

noncomputable section
namespace Gap287.G41.ClassicalTransfer

open Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound
open PairPrimeMoment DIAverage DIMellin

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

def TraceControl {U V : ℝ} (Q W H : ℝ) (B : coprimeDyadicPairs U V → ℕ → ℂ) : Prop :=
  max 1 (U * V / Q) < W → ∀ t ω : ℝ,
    ‖separated Q W B t ω‖ ≤ H * (1 + |t|) ^ 4 * (1 + |ω|) ^ 4

lemma traceControl_fixed {U V Q W H : ℝ} (hw : W ≤ max 1 (U * V / Q))
    (B : coprimeDyadicPairs U V → ℕ → ℂ) : TraceControl Q W H B :=
  fun h => (not_lt_of_ge hw h).elim

lemma traceControl_of_power {U V Q W H p : ℝ} (hp : p ≤ 4) (hH : 0 ≤ H)
    (B : coprimeDyadicPairs U V → ℕ → ℂ)
    (hb : max 1 (U * V / Q) < W → ∀ t ω : ℝ,
      ‖separated Q W B t ω‖ ≤ H * (1 + |t|) ^ p * (1 + |ω|) ^ 4) :
    TraceControl Q W H B := by
  intro hw t ω
  have he : (1 + |t|) ^ p ≤ (1 + |t|) ^ (4 : ℕ) := by
    apply (Real.rpow_le_rpow_of_exponent_le (by simp : 1 ≤ 1 + |t|) hp).trans_eq
    exact Real.rpow_ofNat _ _
  exact (hb hw t ω).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he hH) (by positivity))

def rightPrice (L Q W E H : ℝ) : ℝ :=
  if W ≤ max 1 (L / Q)
  then (Real.exp 301000 + 100000000) * (1 + Q / L) * E
  else traceFactor W * (1 + Q / L) * E + 16 * (10 : ℝ) ^ (21 : ℕ) * H

lemma stretch_twist (ξ : ℂ) : 1 + |(ξ.im - ξ.re) / 2| ≤ stretch ξ := by
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  unfold stretch
  nlinarith [abs_sub ξ.im ξ.re, abs_nonneg ξ.re, abs_nonneg ξ.im,
    mul_nonneg (abs_nonneg ξ.re) (abs_nonneg ξ.im)]

lemma payment_right {U V Q W E H : ℝ} (hU : 0 < U) (hV : 0 < V) (hQ : 0 < Q)
    (hW : 1 ≤ W) (hH : 0 ≤ H) (B : coprimeDyadicPairs U V → ℕ → ℂ)
    (hE : columnEnergy Q B ≤ E) (ht : TraceControl Q W H B) (ξ : ℂ) :
    Real.sqrt (secondBudget Q W B ((ξ.im - ξ.re) / 2)) ≤
      stretch ξ ^ 2 * Real.sqrt (rightPrice (U * V) Q W E H) := by
  let t := (ξ.im - ξ.re) / 2
  have hS := stretch_one ξ
  have hE0 := (columnEnergy_nonneg Q B).trans hE
  have hS4 := one_le_pow₀ hS (n := 4)
  have hh : secondBudget Q W B t ≤ stretch ξ ^ 4 * rightPrice (U * V) Q W E H := by
    unfold secondBudget rightPrice
    split_ifs with hw
    · exact (mul_le_mul_of_nonneg_left hE (by positivity)).trans
        (le_mul_of_one_le_left (by positivity) hS4)
    have hlog := Real.log_nonneg (show 1 ≤ 2 * W by linarith)
    have hfac : 0 ≤ traceFactor W := by unfold traceFactor; positivity
    have htr := sourceTrace_norm (Q := Q) (zero_lt_one.trans_le hW)
      (show 0 ≤ H * (1 + |t|) ^ 4 by positivity) B t (ht (lt_of_not_ge hw) t)
    have hs : (1 + |t|) ^ 4 ≤ stretch ξ ^ 4 :=
      pow_le_pow_left₀ (by positivity) (stretch_twist ξ) 4
    have hre := ((Complex.re_le_norm _).trans htr).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hH) (by positivity))
    rw [mul_add (stretch ξ ^ 4)]
    apply add_le_add
    · exact (mul_le_mul_of_nonneg_left hE (by positivity)).trans
        (le_mul_of_one_le_left (by positivity) hS4)
    · exact (mul_le_mul_of_nonneg_left hre (by norm_num : (0 : ℝ) ≤ 16)).trans_eq (by ring)
  apply (Real.sqrt_le_sqrt hh).trans_eq
  rw [show stretch ξ ^ 4 = (stretch ξ ^ 2) ^ 2 by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _)]

lemma payment_left {U V P D F : ℝ} (hU : 0 < U) (hV : 0 < V)
    (hL : 1 ≤ U * V) (hP : 1 ≤ P) (hF : 1 ≤ F) (hZ : 0 < (U * V) ^ 2 / P) (ξ : ℂ) :
    Real.sqrt (2 * D ^ 2 * U * (MellinBudget.abelCost ξ *
      firstMassBudget U V P ((U * V) ^ 2 / P) F hZ)) ≤
    4 * stretch ξ * Real.sqrt (2 * D ^ 2 * U * firstPrice (U * V) P F) := by
  have hS := stretch_pos ξ
  have ha : MellinBudget.abelCost ξ ≤ (4 * stretch ξ) ^ 2 :=
    (MellinBudget.abelCost_le ξ).trans_eq (by unfold stretch; ring)
  have h₁ := first_price hU hV hL hP hF hZ
  have h₀ := firstMassBudget_nonneg hU hV (zero_lt_one.trans_le hP) hZ (zero_le_one.trans hF)
  have hm := mul_le_mul_of_nonneg_left (mul_le_mul ha h₁ h₀ (sq_nonneg _))
    (show 0 ≤ 2 * D ^ 2 * U by positivity)
  apply (Real.sqrt_le_sqrt hm).trans_eq
  rw [mul_left_comm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

def payment (U V D C P Q Y R F E H : ℝ) : ℝ :=
  2 * (Real.exp 200 * (1 + Real.log (2 * Y))) *
    (max 1 ((C / (2 * Real.pi)) ^ 2 * V / ((U * V) ^ 2 * R))) ^ (1 / 4 : ℝ) *
    Real.sqrt (2 * D ^ 2 * U * firstPrice (U * V) P F) *
    Real.sqrt (rightPrice (U * V) Q (U * V / Q * R) E H)

lemma payment_nonneg {U V D C P Q Y R F E H : ℝ} (hY : 1 ≤ Y) :
    0 ≤ payment U V D C P Q Y R F E H := by
  have hlog := Real.log_nonneg (show 1 ≤ 2 * Y by linarith)
  unfold payment
  exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
    (Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _)) (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _)

theorem spectral_payment {U V D C P Q Y R F E H d : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hL : 1 ≤ U * V) (hP : 1 ≤ P) (hQ : 0 < Q)
    (hY : 1 ≤ Y) (hscale : Y = V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * Q)))
    (hW : 1 ≤ U * V / Q * R) (hF : 1 ≤ F) (hH : 0 ≤ H) (hd : 0 ≤ d)
    (B : coprimeDyadicPairs U V → ℕ → ℂ) (hE : columnEnergy Q B ≤ E)
    (ht : TraceControl Q (U * V / Q * R) H B) (ξ : ℂ) :
    sourceSpectral D P Q Y ((U * V) ^ 2 / P) (U * V / Q * R) F d (by positivity) B ξ ≤
      4 * stretch ξ ^ 3 * d * payment U V D C P Q Y R F E H := by
  have hP0 := zero_lt_one.trans_le hP
  have hR : 0 < R := pos_of_mul_pos_right (zero_lt_one.trans_le hW) (by positivity)
  have hZ : 0 < (U * V) ^ 2 / P := by positivity
  have hs : Y = C / (2 * Real.pi) * V * Real.sqrt U / Real.sqrt (P * Q) := by
    rw [hscale]
    field_simp
  have hc : 0 ≤ cost Y ((U * V) ^ 2 / P) (U * V / Q * R) d := cost_nonneg hY hd
  have hleft := payment_left (D := D) hU hV hL hP hF hZ ξ
  have hright := payment_right hU hV hQ hW hH B hE ht ξ
  unfold sourceSpectral
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hleft hc) hright (Real.sqrt_nonneg _)
    (mul_nonneg hc ((Real.sqrt_nonneg _).trans hleft))).trans_eq
  rw [cost, gain_scale hU hV hP0 hQ hR hs, payment]
  ring

#print axioms spectral_payment
#print axioms traceControl_of_power
end Gap287.G41.ClassicalTransfer
