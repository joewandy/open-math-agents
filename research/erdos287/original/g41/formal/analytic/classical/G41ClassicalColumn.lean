import G41ClassicalTrace
import Erdos287.ClassicalDI.CorrectedBound.SourceBudget

/-! The right column of the actual second Poisson source. The two phases
constant in the frequency cancel exactly within each ordinary trace. -/

noncomputable section
namespace Gap287.G41.ClassicalTransfer

open Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound
open Finset SpectralProbe BesselTransform PairPrimeMoment DIAverage DIBilinear DIMellin
open scoped ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

def twist (Q t : ℝ) (b : ℕ → ℂ) (n : ℕ) : ℂ :=
  b n * geometricMellinPhase t ((n : ℝ) / Q)

def sourceTrace {U V : ℝ} (Q W : ℝ) (B : coprimeDyadicPairs U V → ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ q : coprimeDyadicPairs U V, traceSum (level q) Q W (natCarrier (frequencyWindow Q))
    (natCoefficient (twist Q t (B q)))

def traceFactor (W : ℝ) : ℝ :=
  Real.exp 301000 + 16 * (2 * Real.exp 301200 * (1 + Real.log (2 * W)) * 10000000000000)

def secondBudget {U V : ℝ} (Q W : ℝ) (B : coprimeDyadicPairs U V → ℕ → ℂ) (t : ℝ) : ℝ :=
  if W ≤ max 1 (U * V / Q)
  then (Real.exp 301000 + 100000000) * (1 + Q / (U * V)) * columnEnergy Q B
  else traceFactor W * (1 + Q / (U * V)) * columnEnergy Q B + 16 * (sourceTrace Q W B t).re

lemma level_lower {U V : ℝ} (hU : 0 < U) (hV : 0 < V) (q : coprimeDyadicPairs U V) :
    U * V ≤ ((level q : ℕ) : ℝ) := by
  have hb := dyadicPairWindow_bounds hU.le hV.le q.val
  change U * V ≤ (q.val.val.1 * q.val.val.2 : ℕ)
  rw [Nat.cast_mul]
  exact mul_le_mul hb.1.1 hb.2.1 hV.le (hU.trans_le hb.1.1).le

lemma traceSum_unit (N : ℕ+) (Q W : ℝ) (J : Finset ℤ) (b : ℤ → ℂ) {z : ℂ} (hz : ‖z‖ = 1) :
    traceSum N Q W J (fun n => z * b n) = traceSum N Q W J b := by
  have h : star z * z = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  have he (m n : ℤ) : star (z * b m) * (z * b n) = star (b m) * b n := by
    rw [star_mul, mul_assoc, ← mul_assoc (star z), h, one_mul]
  simp only [traceSum, he]

lemma traceSum_source {U V : ℝ} (C P Q Y W : ℝ)
    (B : coprimeDyadicPairs U V → ℕ → ℂ) (ξ : ℂ) (q : coprimeDyadicPairs U V) :
    traceSum (level q) Q W (natCarrier (frequencyWindow Q))
      (natCoefficient (typeISecondCBColumn C P Q Y B ξ q)) =
    traceSum (level q) Q W (natCarrier (frequencyWindow Q))
      (natCoefficient (twist Q ((ξ.im - ξ.re) / 2) (B q))) := by
  let z := geometricMellinPhase (-ξ.re) ((q.val.val.2 : ℝ) / V) *
    geometricMellinPhase (ξ.im - ξ.re) (typeISecondCPhaseScale Y P Q C q.val.val.1 q.val.val.2)
  have hz : ‖z‖ = 1 := by simp only [z, norm_mul, geometricMellinPhase_norm, one_mul]
  have he : natCoefficient (typeISecondCBColumn C P Q Y B ξ q) =
      fun n => z * natCoefficient (twist Q ((ξ.im - ξ.re) / 2) (B q)) n := by
    funext n
    unfold natCoefficient typeISecondCBColumn twist z
    ring
  rw [he, traceSum_unit _ _ _ _ _ hz]

theorem second_column {U V Q W : ℝ} (hU : 0 < U) (hV : 0 < V) (hQ : 0 < Q)
    (hW : 1 ≤ W) (C P Y : ℝ) (B : coprimeDyadicPairs U V → ℕ → ℂ) (ξ : ℂ)
    (hn0 : ∀ n ∈ natCarrier (frequencyWindow Q), n ≠ 0) :
    (∑ q : coprimeDyadicPairs U V, rightEnergy Q W (natCarrier (frequencyWindow Q))
      (fun q => natCoefficient (typeISecondCBColumn C P Q Y B ξ q)) hn0 q) ≤
        secondBudget Q W B ((ξ.im - ξ.re) / 2) := by
  let J := natCarrier (frequencyWindow Q)
  let b := fun q => natCoefficient (typeISecondCBColumn C P Q Y B ξ q)
  have hJ := MellinBudget.frequencyWindow_inWindow hQ
  have he (q) : ExchangeBudget.coefficientMass J (b q) =
      ∑ n ∈ frequencyWindow Q, ‖B q n‖ ^ 2 := by
    simp only [b, J, ExchangeBudget.coefficientMass, natCoefficient_energy, typeISecondCBColumn_norm]
  have hr (q : coprimeDyadicPairs U V) :
      1 + Q / (level q : ℕ) ≤ 1 + Q / (U * V) :=
    add_le_add le_rfl (div_le_div_of_nonneg_left hQ.le (mul_pos hU hV) (level_lower hU hV q))
  unfold secondBudget
  split_ifs with hw
  · rw [columnEnergy, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q _
    have hl : W ≤ max 1 ((level q : ℝ) / Q) :=
      hw.trans (max_le_max le_rfl (div_le_div_of_nonneg_right (level_lower hU hV q) hQ.le))
    apply (column_fixed (level q) hQ (zero_lt_one.trans_le hW) hl J (b q) hJ hn0).trans
    rw [fixedBudget, he]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hr q) (by positivity))
      (sum_nonneg fun _ _ => sq_nonneg _)
  · rw [columnEnergy, sourceTrace, Complex.re_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro q _
    apply (column_trace (level q) hQ hW J (b q) hJ hn0).trans
    rw [traceBudget, regularCost, he]
    have hc : 0 ≤ traceFactor W := by
      have hlog := Real.log_nonneg (show 1 ≤ 2 * W by linarith)
      unfold traceFactor
      positivity
    have hl := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hr q) hc)
      (sum_nonneg (s := frequencyWindow Q) (fun n _ => sq_nonneg ‖B q n‖))
    dsimp only [J, b]
    rw [traceSum_source]
    apply le_trans _ (add_le_add hl le_rfl)
    unfold traceFactor
    exact le_of_eq (by ring)

#print axioms traceSum_source
#print axioms second_column

end Gap287.G41.ClassicalTransfer
