import G41ClassicalColumn
import Erdos287.ClassicalDI.IntervalMean.TestSeparation

/-! Logarithmic Fourier separation at every physical modulus. All signed
determinant coefficients stay inside the two frequency sums. -/

noncomputable section
namespace Gap287.G41.ClassicalTransfer

open Erdos287 Erdos287.ClassicalDI
open Finset MeasureTheory SpectralProbe PairPrimeMoment DIAverage DIBilinear DIMellin

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

def rectangle (M : ℕ+) (Q : ℝ) (b : ℕ → ℂ) (ω : ℝ) : ℂ :=
  ∑ n ∈ frequencyWindow Q, ∑ m ∈ frequencyWindow Q,
    (star (b m) * IntervalMean.logPhase (ω / 2) m) *
    (b n * IntervalMean.logPhase (ω / 2) n) *
    positiveKloostermanCoefficient M n m

def separated {U V : ℝ} (Q W : ℝ) (B : coprimeDyadicPairs U V → ℕ → ℂ) (t ω : ℝ) : ℂ :=
  ∑ q : coprimeDyadicPairs U V,
    ∑ c ∈ IntervalMean.sourceExchangeLevels (level q : ℝ) Q W,
      IntervalMean.unitPhase (ω * IntervalMean.testMellinCenter W (level q * c)) *
        rectangle (level q * c) Q (twist Q t (B q)) ω

theorem traceSum_nat (N : ℕ+) (Q W : ℝ) (b : ℕ → ℂ) :
    traceSum N Q W (natCarrier (frequencyWindow Q)) (natCoefficient b) =
      ∑ c ∈ IntervalMean.sourceExchangeLevels (N : ℝ) Q W,
        ∑ n ∈ frequencyWindow Q, ∑ m ∈ frequencyWindow Q,
          (star (b m) * b n * positiveKloostermanCoefficient (N * c) n m) *
            (Tests.phi W (4 * Real.pi * Real.sqrt ((n : ℝ) * m) / ((N * c : ℕ+) : ℝ)) : ℂ) := by
  let J := natCarrier (frequencyWindow Q)
  have he (A : ℤ → ℤ → ℂ) : (∑ n : J, ∑ m : J, A n m) =
      ∑ n ∈ frequencyWindow Q, ∑ m ∈ frequencyWindow Q, A n m := by
    calc
      _ = ∑ n ∈ J, ∑ m ∈ J, A n m := by
        rw [← sum_coe_sort J]
        apply sum_congr rfl
        intro n _
        rw [← sum_coe_sort J]
      _ = _ := by simp only [J, natCarrier_sum]
  unfold traceSum
  apply sum_congr rfl
  intro c _
  let A := fun n m : ℤ => star (natCoefficient b m) * natCoefficient b n *
    (levelKloostermanCoefficient N c n m *
      (Tests.phi W (4 * Real.pi * Real.sqrt ((n : ℝ) * m) / ((N : ℝ) * (c : ℝ))) : ℂ))
  change (∑ n : J, ∑ m : J, A n m) = _
  rw [he]
  simp only [A, natCoefficient, Int.toNat_natCast, Int.cast_natCast, levelKloostermanCoefficient,
    PNat.mul_coe, Nat.cast_mul, mul_assoc]

def fourierTerm (M : ℕ+) (W : ℝ) (b : ℕ → ℂ) (n m : ℕ) (ω : ℝ) : ℂ :=
  (star (b m) * b n * positiveKloostermanCoefficient M n m) *
    (Tests.densityFourierDensity ω * IntervalMean.unitPhase (ω * IntervalMean.testMellinCenter W M) *
      IntervalMean.logPhase (ω / 2) n * IntervalMean.logPhase (ω / 2) m)

lemma fourierTerm_integrable (M : ℕ+) (W : ℝ) (b : ℕ → ℂ) (n m : ℕ) :
    Integrable (fourierTerm M W b n m) :=
  (IntervalMean.phi_fourier_integrable W M n m).const_mul _

theorem sourceTrace_fourier {U V Q W : ℝ} (hW : 0 < W)
    (B : coprimeDyadicPairs U V → ℕ → ℂ) (t : ℝ) :
    Integrable (fun ω : ℝ => Tests.densityFourierDensity ω * separated Q W B t ω) ∧
      sourceTrace Q W B t =
        ∫ ω : ℝ, Tests.densityFourierDensity ω * separated Q W B t ω := by
  let I := frequencyWindow Q
  let S := fun q : coprimeDyadicPairs U V => IntervalMean.sourceExchangeLevels (level q : ℝ) Q W
  let F := fun q c => fourierTerm (level q * c) W (twist Q t (B q))
  have hi (q c n m) : Integrable (F q c n m) := fourierTerm_integrable _ _ _ _ _
  have he : (fun ω : ℝ => Tests.densityFourierDensity ω * separated Q W B t ω) =
      fun ω : ℝ => ∑ q : coprimeDyadicPairs U V, ∑ c ∈ S q,
        ∑ n ∈ I, ∑ m ∈ I, F q c n m ω := by
    funext ω
    unfold separated
    rw [mul_sum]
    apply sum_congr rfl
    intro q _
    rw [mul_sum]
    apply sum_congr rfl
    intro c _
    unfold rectangle
    rw [mul_sum, mul_sum]
    apply sum_congr rfl
    intro n _
    rw [mul_sum, mul_sum]
    apply sum_congr rfl
    intro m _
    dsimp only [F, fourierTerm]
    ring
  have hi₁ (q c n) := integrable_finsetSum I (fun m _ => hi q c n m)
  have hi₂ (q c) := integrable_finsetSum I (fun n _ => hi₁ q c n)
  have hi₃ (q) := integrable_finsetSum (S q) (fun c _ => hi₂ q c)
  rw [he]
  refine ⟨integrable_finsetSum univ (fun q _ => hi₃ q), ?_⟩
  rw [sourceTrace, integral_finsetSum univ (fun q _ => hi₃ q)]
  apply sum_congr rfl
  intro q _
  rw [traceSum_nat, integral_finsetSum (S q) (fun c _ => hi₂ q c)]
  apply sum_congr rfl
  intro c _
  rw [integral_finsetSum I (fun n _ => hi₁ q c n)]
  apply sum_congr rfl
  intro n hn
  rw [integral_finsetSum I (fun m _ => hi q c n m)]
  apply sum_congr rfl
  intro m hm
  have hn0 : (0 : ℝ) < n := by exact_mod_cast frequencyWindow_pos hn
  have hm0 : (0 : ℝ) < m := by exact_mod_cast frequencyWindow_pos hm
  dsimp only [F, fourierTerm]
  rw [IntervalMean.phi_fourier_separation hW hn0 hm0, integral_const_mul]

lemma density_six : Tests.densityFourierBudget 6 ≤ (10 : ℝ) ^ (18 : ℕ) := by
  have hc : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hc0 : 0 < 2 * Real.pi := by positivity
  have hi : 1 / (2 * Real.pi) ≤ 1 := (div_le_one hc0).mpr hc
  have hp : (2 * Real.pi) ^ 6 ≤ (8 : ℝ) ^ 6 :=
    pow_le_pow_left₀ (by positivity) (by linarith [Real.pi_lt_four]) _
  have hinv : ((2 * Real.pi) ^ 6)⁻¹ ≤ 1 := (inv_le_one₀ (pow_pos hc0 6)).mpr (one_le_pow₀ hc)
  have h0 := Tests.densityComplex_deriv_l1_bound 0 (by norm_num : 0 ≤ 12)
  have h6 := Tests.densityComplex_deriv_l1_bound 6 (by norm_num : 6 ≤ 12)
  norm_num only [pow_zero, mul_one, iteratedDeriv_zero] at h0
  unfold Tests.densityFourierBudget
  calc
    _ ≤ 1 * (1 + (8 : ℝ) ^ 6) * (1 + 1 * (100 : ℝ) ^ 6) := by gcongr
    _ ≤ _ := by norm_num

/-- Four powers of growth are available to a bound on the separated sum. -/
theorem sourceTrace_norm {U V Q W H : ℝ} (hW : 0 < W) (hH : 0 ≤ H)
    (B : coprimeDyadicPairs U V → ℕ → ℂ) (t : ℝ)
    (hb : ∀ ω : ℝ, ‖separated Q W B t ω‖ ≤ H * (1 + |ω|) ^ 4) :
    ‖sourceTrace Q W B t‖ ≤ (10 : ℝ) ^ (21 : ℕ) * H := by
  have hh := sourceTrace_fourier (Q := Q) hW B t
  have hp (ω : ℝ) : ‖Tests.densityFourierDensity ω * separated Q W B t ω‖ ≤
      ((2 : ℝ) ^ 5 * 10 ^ (18 : ℕ) * H) * (1 + ω ^ 2)⁻¹ := by
    rw [norm_mul]
    apply (mul_le_mul_of_nonneg_left (hb ω) (norm_nonneg _)).trans
    apply (le_mul_inv_iff₀ (by positivity : 0 < 1 + ω ^ 2)).mpr
    have hsq : 1 + ω ^ 2 ≤ (1 + |ω|) ^ 2 := by nlinarith [abs_nonneg ω, sq_abs ω]
    have hpow : (1 + |ω|) ^ 6 ≤ (2 : ℝ) ^ 5 * (1 + |ω| ^ 6) := by
      simpa only [one_pow] using add_pow_le zero_le_one (abs_nonneg ω) 6
    have hd := (Tests.densityFourierDensity_weighted_bound 6 ω).trans density_six
    calc
      _ ≤ ‖Tests.densityFourierDensity ω‖ * (H * (1 + |ω|) ^ 4) * (1 + |ω|) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (1 + |ω|) ^ 6 * ‖Tests.densityFourierDensity ω‖ * H := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hH
        apply (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hd (by positivity)
  rw [hh.2]
  apply (norm_integral_le_integral_norm _).trans
  apply (integral_mono hh.1.norm (integrable_inv_one_add_sq.const_mul _) hp).trans
  rw [integral_const_mul, integral_univ_inv_one_add_sq]
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) hH

#print axioms sourceTrace_norm
#print axioms traceSum_nat
#print axioms sourceTrace_fourier

end Gap287.G41.ClassicalTransfer
