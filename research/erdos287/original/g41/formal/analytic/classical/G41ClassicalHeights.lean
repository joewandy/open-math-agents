import Erdos287.ClassicalDI.CorrectedBound.GeometryTrace

/-! Two independent exceptional heights in the native mixed-cusp trace.
The spectrum is the spectral measure of the pinned Laplacian. No
enumeration of exceptional forms or strengthened gap is assumed. -/

noncomputable section
namespace Gap287.G41.ClassicalTransfer

open Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound
open MeasureTheory Set Filter MaassPoincare KuznetsovRadial SpectralResolution
  SpectralProbe BesselTransform DIBilinear
open scoped ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

def gain (Y Z W : ℝ) := (max 1 (Y ^ 2 / (Z * W))) ^ (1 / 4 : ℝ)

lemma gain_nonneg (Y Z W : ℝ) : 0 ≤ gain Y Z W :=
  Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _

def column {N : ℕ} (hN : 0 < N) (P Z : ℝ) (I : Finset ℤ) (a : ℤ → ℂ)
    (hn : ∀ n ∈ I, n ≠ 0) : ℝ :=
  Real.exp 301000 * (1 + P / N) * (∑ n ∈ I, ‖a n‖ ^ 2) +
    IntervalMean.surfaceMass hN Z I a hn

lemma column_nonneg {N : ℕ} (hN : 0 < N) {P Z : ℝ} (hP : 0 < P) (hZ : 0 < Z)
    (I : Finset ℤ) (a : ℤ → ℂ) (hn : ∀ n ∈ I, n ≠ 0) :
    0 ≤ column hN P Z I a hn :=
  add_nonneg (by positivity) (IntervalMean.surfaceMass_nonneg hN hZ.le I a hn)

def cost (Y Z W d : ℝ) :=
  2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * d) * gain Y Z W

lemma cost_nonneg {Y Z W d : ℝ} (hY : 1 ≤ Y) (hd : 0 ≤ d) : 0 ≤ cost Y Z W d := by
  have hlog := Real.log_nonneg (show 1 ≤ 2 * Y by linarith)
  exact mul_nonneg (by positivity) (gain_nonneg _ _ _)

/-- On the half-open exceptional band put one power on each column.
The endpoint 1/4 belongs to the ordinary spectrum. -/
theorem profile_bound {N : ℕ} (hN : 0 < N) (T : ℝ) {Y Z W : ℝ}
    (g : LogTest Y) (hY : 1 ≤ Y) (hZ : 0 < Z) (hW : 0 < W) (same : Bool)
    (r : spectrum ℝ (bandLaplacian hN T)) (hr : (3 / 16 : ℝ) ≤ r.val) :
    ‖bandProfile hN T g hY same r‖ ≤ cost Y Z W (derivativeBudget g) *
      growthRootWeight (bandLaplacian hN T) Z hZ r *
      growthRootWeight (bandLaplacian hN T) W hW r := by
  let C := 2 * (Real.exp 200 * (1 + Real.log (2 * Y)) * derivativeBudget g)
  have hbase := diRegularBudget_nonneg g hY
  have hC : 0 ≤ C := mul_nonneg (by norm_num) hbase
  by_cases hreg : 1 / 4 ≤ r.val
  · have h : ‖bandProfile hN T g hY same r‖ ≤ C * decayingRegularSurfaceWeight r.val := by
      have hmul := mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left hbase (by norm_num : (1 : ℝ) ≤ 2))
        (decayingRegularSurfaceWeight_nonneg r.val)
      cases same
      · exact (oppositeRegularProfile_upper hN T g hY r hreg).trans hmul
      · change ‖CorrectedBound.completeSameSignProfile hN T g hY r‖ ≤ _
        rw [CorrectedBound.completeSameSignProfile_regular hN T g hY r hreg]
        exact (sameSignRegularProfile_upper hN T g hY r).trans hmul
    have hg : 1 ≤ gain Y Z W := Real.one_le_rpow (le_max_left _ _) (by norm_num)
    apply h.trans
    change _ ≤ C * gain Y Z W *
      (Z ^ Real.sqrt (1 / 4 - r.val) * Real.sqrt (decayingRegularSurfaceWeight r.val)) *
      (W ^ Real.sqrt (1 / 4 - r.val) * Real.sqrt (decayingRegularSurfaceWeight r.val))
    rw [Real.sqrt_eq_zero_of_nonpos (by linarith : 1 / 4 - r.val ≤ 0),
      Real.rpow_zero, Real.rpow_zero, one_mul, mul_assoc (C * gain Y Z W),
      Real.mul_self_sqrt (decayingRegularSurfaceWeight_nonneg _)]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC hg)
      (decayingRegularSurfaceWeight_nonneg _)
  · have he : r.val ∈ IntervalMean.exceptionalBand := ⟨hr, lt_of_not_ge hreg⟩
    have he' : r.val ∈ Selberg.exceptionalSpectralBand := ⟨hr, he.2.le⟩
    have h : ‖bandProfile hN T g hY same r‖ ≤ C * Y ^ (2 * Real.sqrt (1 / 4 - r.val)) := by
      cases same
      · exact CorrectedBound.oppositeRegularProfile_exceptional_upper hN T g hY r he'
      · change ‖CorrectedBound.completeSameSignProfile hN T g hY r‖ ≤ _
        rw [CorrectedBound.completeSameSignProfile_exceptional hN T g hY r he.2.le]
        exact CorrectedBound.sameSignExceptionalProfile_upper hN T g hY r he'
    have hs := IntervalMean.exceptionalBand_parameter he
    have hb := SpectralProbe.exceptional_growth_balance (zero_lt_one.trans_le hY)
      hZ hW hs.1 hs.2
    have hd : decayingRegularSurfaceWeight r.val = 1 := by
      simp only [decayingRegularSurfaceWeight, regularSurfaceWeight,
        Real.sqrt_eq_zero_of_nonpos (show r.val - 1 / 4 ≤ 0 by linarith [he.2]),
        mul_zero, Real.cosh_zero, add_zero, one_pow, div_one]
    apply (h.trans (mul_le_mul_of_nonneg_left hb hC)).trans_eq
    simp only [cost, gain, growthRootWeight, ContinuousMap.coe_mk, hd, Real.sqrt_one, mul_one, C]
    ring

/-- Native mixed pairing, with both exceptional masses retained. Only
the first vector is transported by the normalising unitary. -/
theorem mixed {u v : ℕ} (w : CuspNormalizer.Data u v)
    (hu : 0 < u) (hv : 0 < v) (T : ℝ) (hT : 1 / 4 ≤ T)
    (I J : Finset ℤ) (a b : ℤ → ℂ) {P Q Y Z W : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hZ : 0 < Z) (hW : 0 < W)
    (g : LogTest Y) (hY : 1 ≤ Y)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ n ∈ J, n ≠ 0)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (hmQ : ∀ n ∈ J, (n.natAbs : ℝ) ≤ 2 * Q) (same : Bool) :
    ‖CorrectedBound.mixedBandPairing w hu hv T g hY I J a b hn0 hm0 same‖ ≤
      cost Y Z W (derivativeBudget g) *
        Real.sqrt (column (Nat.mul_pos hu hv) P Z I a hn0) *
        Real.sqrt (column (Nat.mul_pos hu hv) Q W J (fun n => conj (b n)) hm0) := by
  let hN := Nat.mul_pos hu hv
  let M := bandLaplacian hN T
  let hM := bandLaplacian_isSelfAdjoint hN T
  let x := CuspTransport.unitary w hu (bandCoefficientVector hN T I (fun n => conj (a n)) hn0)
  let y := bandCoefficientVector hN T J b hm0
  let f := bandProfile hN T g hY same
  let s := growthRootWeight M Z hZ
  let t := growthRootWeight M W hW
  let K := cost Y Z W (derivativeBudget g)
  have hx := Selberg.bandCoefficientVector_selberg_support hN T I (fun n => conj (a n)) hn0
  have hy := Selberg.bandCoefficientVector_selberg_support hN T J b hm0
  have hp : ∀ᵐ r ∂scalarMeasure M hM y, ‖f r‖ ≤ K * s r * t r := by
    filter_upwards [hy] with r hr
    exact profile_bound hN T g hY hZ hW same r hr.1
  have hc := complexContinuousCalculus_weighted_cauchy M hM f s t
    (growthRootWeight_pos M Z hZ) x y hp
  have ha : (∫ r, s r ^ 2 ∂scalarMeasure M hM x) ≤ column hN P Z I a hn0 := by
    have hmu := band_scalarMeasure_unitary w hu hv T hM _
      (bandCoefficientVector_projection hN T I (fun n => conj (a n)) hn0)
    change scalarMeasure M hM x =
      scalarMeasure M hM (bandCoefficientVector hN T I (fun n => conj (a n)) hn0) at hmu
    rw [hmu]
    simpa only [column, Complex.norm_conj, Complex.conj_conj] using
      growthRootWeight_column_mass hN T hT Z hZ I (fun n => conj (a n)) hP hn0 hnP hx
  have hb : (∫ r, t r ^ 2 ∂scalarMeasure M hM y) ≤
      column hN Q W J (fun n => conj (b n)) hm0 := by
    simpa only [column, Complex.norm_conj] using
      growthRootWeight_column_mass hN T hT W hW J b hQ hm0 hmQ hy
  have hA := column_nonneg hN hP hZ I a hn0
  have hB := column_nonneg hN hQ hW J (fun n => conj (b n)) hm0
  have hK : 0 ≤ K := cost_nonneg hY (derivativeBudget_nonneg _)
  apply (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (mul_nonneg hK (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB]
  exact hc.trans (mul_le_mul (mul_le_mul_of_nonneg_left ha (sq_nonneg _)) hb
    (integral_nonneg (fun r => sq_nonneg (t r))) (mul_nonneg (sq_nonneg _) hA))

open DIAverage

def level {U V : ℝ} (q : coprimeDyadicPairs U V) : ℕ+ :=
  ⟨q.val.val.1 * q.val.val.2, Nat.mul_pos (coprimePair_left_pos q) (coprimePair_right_pos q)⟩

def rightEnergy {U V : ℝ} (Q W : ℝ) (J : Finset ℤ)
    (b : coprimeDyadicPairs U V → ℤ → ℂ) (hm0 : ∀ n ∈ J, n ≠ 0)
    (q : coprimeDyadicPairs U V) : ℝ :=
  column (level q).pos Q W J (fun n => conj (b q n)) hm0

/-- Average at the actual coprime levels, leaving the second exceptional
height and its exact arithmetic coefficient array untouched. -/
theorem family {U V P Q D Y Z W d : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hP : 0 < P) (hQ : 0 < Q)
    (hD : 0 ≤ D) (hd : 0 ≤ d) (hZ : 0 < Z) (hW : 0 < W)
    (I J : Finset ℤ) (a : ℤ → ℂ) (b : coprimeDyadicPairs U V → ℤ → ℂ)
    (hn0 : ∀ n ∈ I, n ≠ 0) (hm0 : ∀ n ∈ J, n ≠ 0)
    (g : coprimeDyadicPairs U V → LogTest Y) (hY : 1 ≤ Y)
    (hg : ∀ q, derivativeBudget (g q) ≤ d)
    (hnP : ∀ n ∈ I, (n.natAbs : ℝ) ≤ 2 * P)
    (hmQ : ∀ n ∈ J, (n.natAbs : ℝ) ≤ 2 * Q)
    (same : Bool) (T : ℝ) (hT : 1 / 4 ≤ T) :
    ‖CorrectedBound.mixedFamily D T I J a b hn0 hm0 g hY same‖ ≤ cost Y Z W d *
      Real.sqrt (2 * D ^ 2 * U * ∑ q : coprimeDyadicPairs U V,
        CorrectedBound.firstFamilyEnergy P Z I a hn0 q) *
      Real.sqrt (∑ q : coprimeDyadicPairs U V, rightEnergy Q W J b hm0 q) := by
  let A := CorrectedBound.firstFamilyEnergy (U := U) (V := V) P Z I a hn0
  let B := rightEnergy Q W J b hm0
  let weights := fun q : coprimeDyadicPairs U V => D * Real.sqrt (q.val.val.1 : ℝ)
  let f := fun q : coprimeDyadicPairs U V =>
    CorrectedBound.mixedBandPairing (coprimeNormalizer q)
      (coprimePair_left_pos q) (coprimePair_right_pos q) T (g q) hY
      I J a (b q) hn0 hm0 same
  have hA (q) : 0 ≤ A q := column_nonneg (level q).pos hP hZ I a hn0
  have hB (q) : 0 ≤ B q := column_nonneg (level q).pos hQ hW J (fun n => conj (b q n)) hm0
  have hK : 0 ≤ cost Y Z W d := cost_nonneg hY hd
  have hpt (q) : ‖f q‖ ≤ cost Y Z W d * Real.sqrt (A q) * Real.sqrt (B q) := by
    apply (mixed (coprimeNormalizer q) (coprimePair_left_pos q) (coprimePair_right_pos q)
      T hT I J a (b q) hP hQ hZ hW (g q) hY hn0 hm0 hnP hmQ same).trans
    have hlog := Real.log_nonneg (show 1 ≤ 2 * Y by linarith)
    have hc : cost Y Z W (derivativeBudget (g q)) ≤ cost Y Z W d :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hg q) (by positivity)) (by norm_num)) (gain_nonneg _ _ _)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hh := norm_weighted_sum_le weights A B f hK
    (fun q => by dsimp [weights]; positivity) hA hB hpt
  have hfirst : (∑ q : coprimeDyadicPairs U V, weights q ^ 2 * A q) ≤
      2 * D ^ 2 * U * ∑ q : coprimeDyadicPairs U V, A q := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q _
    have hu := (dyadicPairWindow_bounds hU.le hV.le q.val).1.2
    dsimp only [weights]
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    apply mul_le_mul_of_nonneg_right _ (hA q)
    exact (mul_le_mul_of_nonneg_left hu (sq_nonneg D)).trans_eq (by ring)
  exact hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hfirst) hK) (Real.sqrt_nonneg _))

#print axioms family
#print axioms profile_bound
#print axioms mixed

end Gap287.G41.ClassicalTransfer
