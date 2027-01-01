import G41ClassicalHeights
import Erdos287.ClassicalDI.IntervalMean.InitialGeometry
import Erdos287.ClassicalDI.IntervalMean.NativeSource
import Erdos287.ClassicalDI.IntervalMean.Mass
import Erdos287.ClassicalDI.Tests.DerivativeBudget

/-! A single actual level and arbitrary complex coefficients. The physical
term retains its real part, so the outer level average remains available. -/

noncomputable section
namespace Gap287.G41.ClassicalTransfer

open Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound
open MeasureTheory Set Filter SpectralProbe BesselTransform
open scoped Topology ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

def traceSum (N : ℕ+) (Q W : ℝ) (J : Finset ℤ) (b : ℤ → ℂ) : ℂ :=
  ∑ c ∈ IntervalMean.sourceExchangeLevels (N : ℝ) Q W, ∑ n : J, ∑ m : J,
    star (b m) * b n * (levelKloostermanCoefficient N c n m *
      (Tests.phi W (4 * Real.pi * Real.sqrt ((n.val : ℝ) * m.val) /
        ((N : ℝ) * (c : ℝ))) : ℂ))

def regularCost (N : ℕ+) (Q W : ℝ) (J : Finset ℤ) (b : ℤ → ℂ) : ℝ :=
  2 * Real.exp 301200 * (1 + Real.log (2 * W)) * 10000000000000 *
    (1 + Q / (N : ℕ)) * ExchangeBudget.coefficientMass J b

def traceBudget (N : ℕ+) (Q W : ℝ) (J : Finset ℤ) (b : ℤ → ℂ) : ℝ :=
  Real.exp 301000 * (1 + Q / (N : ℕ)) * ExchangeBudget.coefficientMass J b +
    16 * (regularCost N Q W J b + (traceSum N Q W J b).re)

def fixedBudget (N : ℕ+) (Q : ℝ) (J : Finset ℤ) (b : ℤ → ℂ) : ℝ :=
  (Real.exp 301000 + 100000000) * (1 + Q / (N : ℕ)) * ExchangeBudget.coefficientMass J b

lemma inWindow_pos {J : Finset ℤ} {Q : ℝ} (hQ : 0 < Q) (hJ : IntervalMean.InWindow J Q) :
    ∀ n ∈ J, 0 < n := by
  intro n hn
  exact_mod_cast hQ.trans_le (hJ n hn).1

lemma inWindow_upper {J : Finset ℤ} {Q : ℝ} (hQ : 0 < Q) (hJ : IntervalMean.InWindow J Q) :
    ∀ n ∈ J, (n.natAbs : ℝ) ≤ 2 * Q := by
  intro n hn
  rw [Nat.cast_natAbs, abs_of_nonneg (inWindow_pos hQ hJ n hn).le]
  exact (hJ n hn).2

theorem physical_eq_traceSum (N : ℕ+) {Q W : ℝ} (hQ : 0 < Q) (hW : 1 ≤ W)
    (J : Finset ℤ) (b : ℤ → ℂ) (hJ : IntervalMean.InWindow J Q) (hn0 : ∀ n ∈ J, n ≠ 0) :
    IntervalMean.physicalBilinear (Tests.logTest W hW) (zero_lt_one.trans_le hW) N J b b hn0 =
      traceSum N Q W J b := by
  have hN : (0 : ℝ) < N := by exact_mod_cast N.pos
  have hw := Tests.levelWeight_dyadic_one hN (le_refl (N : ℝ)) (by linarith)
  have he (n m : J) := IntervalMean.weighted_physical_sum_eq hN hQ hW N
    (inWindow_pos hQ hJ n n.property) (inWindow_pos hQ hJ m m.property)
    (hJ n n.property).1 (hJ n n.property).2 (hJ m m.property).1 (hJ m m.property).2
  simp only [hw, one_mul] at he
  unfold IntervalMean.physicalBilinear traceSum
  simp_rw [he]
  simp only [Tests.logTest_physical, Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext n
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

theorem surfaceMass_trace (N : ℕ+) {Q W : ℝ} (hQ : 0 < Q) (hW : 1 ≤ W)
    (J : Finset ℤ) (b : ℤ → ℂ) (hJ : IntervalMean.InWindow J Q) (hn0 : ∀ n ∈ J, n ≠ 0) :
    IntervalMean.surfaceMass N.pos W J (fun n => conj (b n)) hn0 ≤
      16 * (regularCost N Q W J b + (traceSum N Q W J b).re) := by
  let g := Tests.logTest W hW
  have hn := inWindow_pos hQ hJ
  have hnQ := inWindow_upper hQ hJ
  have ht := IntervalMean.nativeTraceBandPairing_tendsto g hW N J b b hn hn0
  rw [physical_eq_traceSum N hQ hW J b hJ hn0] at ht
  have hlim : Tendsto (fun j : ℕ => 16 * (regularCost N Q W J b +
      (IntervalMean.nativeTraceBandPairing g hW N (j : ℝ) J b b hn0).re))
      atTop (𝓝 (16 * (regularCost N Q W J b + (traceSum N Q W J b).re))) :=
    (tendsto_const_nhds.add ((Complex.continuous_re.tendsto _).comp ht)).const_mul 16
  apply ge_of_tendsto hlim
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with j hj
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hU : (1 : ℝ) / 4 ≤ j := by linarith
  have hA := ExchangeBudget.coefficientMass_nonneg J b
  have he := ExchangeBudget.Signed.norm_spectralError_le g hW N j J b b hQ hn hnQ hA rfl rfl
  have hre : (ExchangeBudget.Signed.spectralError g hW N j J b b hn0).re ≤
      regularCost N Q W J b := by
    apply ((Complex.re_le_norm _).trans he).trans
    have hlog := Real.log_nonneg (show 1 ≤ 2 * W by linarith)
    unfold regularCost
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Tests.logTest_derivativeBudget W hW) (by positivity))
      (by positivity)) hA
  have hmass := IntervalMean.surfaceMass_le_source_pairing N.pos j hU W hW J
    (fun n => conj (b n)) hn0
  rw [IntervalMean.nativeTraceBandPairing_partition g hW N _ hU, Complex.sub_re, Complex.neg_re]
  dsimp only [g] at *
  linarith only [hmass, hre]

theorem column_trace (N : ℕ+) {Q W : ℝ} (hQ : 0 < Q) (hW : 1 ≤ W)
    (J : Finset ℤ) (b : ℤ → ℂ) (hJ : IntervalMean.InWindow J Q) (hn0 : ∀ n ∈ J, n ≠ 0) :
    column N.pos Q W J (fun n => conj (b n)) hn0 ≤ traceBudget N Q W J b := by
  simp only [column, traceBudget, Complex.norm_conj, ExchangeBudget.coefficientMass]
  exact add_le_add le_rfl (surfaceMass_trace N hQ hW J b hJ hn0)

theorem column_fixed (N : ℕ+) {Q W : ℝ} (hQ : 0 < Q) (hW : 0 < W)
    (hWQ : W ≤ max 1 ((N : ℝ) / Q)) (J : Finset ℤ) (b : ℤ → ℂ)
    (hJ : IntervalMean.InWindow J Q) (hn0 : ∀ n ∈ J, n ≠ 0) :
    column N.pos Q W J (fun n => conj (b n)) hn0 ≤ fixedBudget N Q J b := by
  have hmax := zero_lt_one.trans_le (le_max_left 1 ((N : ℝ) / Q))
  have hs := IntervalMean.surfaceMass_scale N.pos hmax hW J (fun n => conj (b n)) hn0
  rw [max_eq_left ((div_le_one hmax).mpr hWQ), Real.one_rpow, one_mul] at hs
  have hh := hs.trans (CorrectedBound.fixed_surface_mass_bound N.pos J
    (fun n => conj (b n)) hQ hn0 (inWindow_upper hQ hJ))
  simp only [column, fixedBudget, ExchangeBudget.coefficientMass, Complex.norm_conj] at *
  exact (add_le_add le_rfl hh).trans_eq (by ring)

#print axioms physical_eq_traceSum
#print axioms surfaceMass_trace
#print axioms column_trace
#print axioms column_fixed

end Gap287.G41.ClassicalTransfer
