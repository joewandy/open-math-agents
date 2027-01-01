import G41ClassicalColumn

/-! Both exact source integrands of the second Poisson geometry. No loss
of the square root on the first-column partial-summation cost. -/

noncomputable section
namespace Gap287.G41.ClassicalTransfer

open Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound
open Finset Filter MeasureTheory MaassPoincare KuznetsovRadial
  SpectralProbe BesselTransform PairPrimeMoment DIAverage DIBilinear DIMellin

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

def sourceDerivative {Y : ℝ} (P P₀ : ℝ) (hY : 100 * Real.exp 6 ≤ Y)
    (negative : Bool) (ξ : ℂ) :=
  derivativeBudget (typeISecondCSourceTest (signedSourceFrequency negative P P₀) Y hY ξ.re ξ.im)

def sourceSpectral {U V : ℝ} (D P Q Y Z W F d : ℝ) (hZ : 0 < Z)
    (B : coprimeDyadicPairs U V → ℕ → ℂ) (ξ : ℂ) :=
  cost Y Z W d *
    Real.sqrt (2 * D ^ 2 * U * (MellinBudget.abelCost ξ * firstMassBudget U V P Z F hZ)) *
    Real.sqrt (secondBudget Q W B ((ξ.im - ξ.re) / 2))

lemma spectral_mono {U V D P Q Y Z W F d A E : ℝ} (hU : 0 < U) (hY : 1 ≤ Y)
    (hd : 0 ≤ d) (hZ : 0 < Z) (B : coprimeDyadicPairs U V → ℕ → ℂ) (ξ : ℂ)
    (hA : A ≤ MellinBudget.abelCost ξ * firstMassBudget U V P Z F hZ)
    (hE : E ≤ secondBudget Q W B ((ξ.im - ξ.re) / 2)) :
    cost Y Z W d * Real.sqrt (2 * D ^ 2 * U * A) * Real.sqrt E ≤
      sourceSpectral D P Q Y Z W F d hZ B ξ := by
  have hc : 0 ≤ cost Y Z W d := cost_nonneg hY hd
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hA (by positivity))) hc)
    (Real.sqrt_le_sqrt hE) (Real.sqrt_nonneg _) (mul_nonneg hc (Real.sqrt_nonneg _))

theorem same_sign {U V D C P Q P₀ Y Z W F : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hD : 0 ≤ D) (hP : 0 < P) (hQ : 0 < Q)
    (hY : 100 * Real.exp 6 ≤ Y) (hZ : 0 < Z) (hW : 1 ≤ W)
    (negative : Bool) (B : coprimeDyadicPairs U V → ℕ → ℂ) (hF : 0 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) (ξ : ℂ) :
    ‖typeISecondCSameSignIntegrand hU hV D C P P₀ Q Y hY negative B ξ‖ ≤
      sourceDerivative P P₀ hY negative ξ * holomorphicSourceBudget U V P Q D (columnEnergy Q B) +
      sourceSpectral D P Q Y Z W F (sourceDerivative P P₀ hY negative ξ) hZ B ξ := by
  let d := sourceDerivative P P₀ hY negative ξ
  let g := fun _ : coprimeDyadicPairs U V =>
    typeISecondCSourceTest (signedSourceFrequency negative P P₀) Y hY ξ.re ξ.im
  let a := typeISecondCHColumn P ξ
  let b := typeISecondCBColumn C P Q Y B ξ
  have hm : ∀ m ∈ frequencyWindow P, 0 < m := fun _ hn => frequencyWindow_pos hn
  have hn : ∀ n ∈ frequencyWindow Q, 0 < n := fun _ hn => frequencyWindow_pos hn
  have hmP : ∀ m ∈ frequencyWindow P, (m : ℝ) ≤ 2 * P :=
    fun _ hmI => (frequencyWindow_bounds hP.le hmI).2
  have hnQ : ∀ n ∈ frequencyWindow Q, (n : ℝ) ≤ 2 * Q :=
    fun _ hnJ => (frequencyWindow_bounds hQ.le hnJ).2
  have hd : 0 ≤ d := derivativeBudget_nonneg _
  have hU0 := zero_lt_one.trans hU
  have hY1 := typeISecondCSource_window_one hY
  have hc : (∑ n ∈ frequencyWindow P, ‖a n‖ ^ 2) ≤ 2 * P := by
    simpa only [a, typeISecondCHColumn_norm, one_pow, sum_const, nsmul_eq_mul, mul_one]
      using frequencyWindow_card hP.le
  have hholo := sameSignHolomorphicFamily_bound hU hV hP hQ hD hd
    (coprimeDyadicPairs U V) coprimeNormalizer _ _ a b hm hn g (fun _ => le_rfl) hmP hnQ hc
  have hleft := source_firstFamilyEnergy_bound hU0 hV hP hZ hF ξ hdiv
  have hright := second_column hU0 hV hQ hW C P Y B ξ (natCarrier_nonzero _ hn)
  apply le_of_tendsto (sameSign_coprime_trace (D := D) hU hV _ _ a b hm hn g hY1).norm
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with j hj
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hs := family hU0 hV hP hQ hD hd hZ (zero_lt_one.trans_le hW)
    (natCarrier (frequencyWindow P)) (natCarrier (frequencyWindow Q))
    (natCoefficient a) (fun q => natCoefficient (b q))
    (natCarrier_nonzero _ hm) (natCarrier_nonzero _ hn) g hY1 (fun _ => le_rfl)
    (natCarrier_length _ hmP) (natCarrier_length _ hnQ) true (j : ℝ) (by linarith)
  apply (norm_sub_le _ _).trans
  refine add_le_add (hholo.trans_eq ?_) (hs.trans (spectral_mono hU0 hY1 hd hZ B ξ hleft hright))
  simp only [b, typeISecondCBColumn_norm, d, holomorphicSourceBudget, columnEnergy]
  ring

theorem opposite {U V D C P Q P₀ Y Z W F : ℝ}
    (hU : 1 < U) (hV : 0 < V) (hD : 0 ≤ D) (hP : 0 < P) (hQ : 0 < Q)
    (hY : 100 * Real.exp 6 ≤ Y) (hZ : 0 < Z) (hW : 1 ≤ W)
    (negative : Bool) (B : coprimeDyadicPairs U V → ℕ → ℂ) (hF : 0 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) (ξ : ℂ) :
    ‖typeISecondCOppositeIntegrand hU hV D C P P₀ Q Y hY negative B ξ‖ ≤
      Real.pi / 2 * sourceSpectral D P Q Y Z W F (sourceDerivative P P₀ hY negative ξ) hZ B ξ := by
  let d := sourceDerivative P P₀ hY negative ξ
  let g := fun _ : coprimeDyadicPairs U V =>
    typeISecondCSourceTest (signedSourceFrequency negative P P₀) Y hY ξ.re ξ.im
  let I := negativeFrequencyWindow P
  let J := natCarrier (frequencyWindow Q)
  let a := typeISecondCHColumnInt P ξ
  let b := fun q => natCoefficient (typeISecondCBColumn C P Q Y B ξ q)
  have hm : ∀ m ∈ I, m < 0 := fun _ hn => negativeFrequencyWindow_neg hn
  have hn : ∀ n ∈ J, 0 < n := natCarrier_positive _ (fun _ hn => frequencyWindow_pos hn)
  have hd : 0 ≤ d := derivativeBudget_nonneg _
  have hU0 := zero_lt_one.trans hU
  have hY1 := typeISecondCSource_window_one hY
  have hleft := source_negative_firstFamilyEnergy_bound hU0 hV hP hZ hF ξ hdiv
  have hright := second_column hU0 hV hQ hW C P Y B ξ (fun n hnJ => ne_of_gt (hn n hnJ))
  let z := ∑ q : coprimeDyadicPairs U V, ((D * Real.sqrt (q.val.val.1 : ℝ) : ℝ) : ℂ) *
    subfamilyOppositeGeometry hU hV (coprimeDyadicPairs U V) I J a b hm hn
      g (zero_lt_one.trans_le hY1) q
  have hr : typeISecondCOppositeIntegrand hU hV D C P P₀ Q Y hY negative B ξ =
      (Real.pi / 2 : ℝ) • z := by
    unfold typeISecondCOppositeIntegrand subfamilyOppositeRawGeometry z subfamilyOppositeGeometry
    simp_rw [mixedOppositeRawGeometry_eq]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro q _
    simp only [Complex.real_smul, I, J, a, b, g]
    ring
  rw [hr, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_of_tendsto (opposite_coprime_trace (D := D) hU hV I J a b hm hn g hY1).norm
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with j hj
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hs := family hU0 hV hP hQ hD hd hZ (zero_lt_one.trans_le hW)
    I J a b (fun m hmI => ne_of_lt (hm m hmI)) (fun n hnJ => ne_of_gt (hn n hnJ))
    g hY1 (fun _ => le_rfl) (fun _ hn => (negativeFrequencyWindow_bounds hP.le hn).2)
    (natCarrier_length _ (fun _ hn => (frequencyWindow_bounds hQ.le hn).2))
    false (j : ℝ) (by linarith)
  exact hs.trans (spectral_mono hU0 hY1 hd hZ B ξ hleft hright)

#print axioms same_sign
#print axioms opposite

end Gap287.G41.ClassicalTransfer
