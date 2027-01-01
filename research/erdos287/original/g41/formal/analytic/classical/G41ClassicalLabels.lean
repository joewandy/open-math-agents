import G41ClassicalReady

/-! The full set of auxiliary correction labels can be summed before
the first Cauchy inequality. Only their total absolute weight is charged. -/
noncomputable section
namespace Gap287.G41.Smooth
open Real Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

variable {ι : Type} {w θ ρ s m D C M N : ℝ} {r h d : ℕ} {A : ℤ} {f B : ℕ+}
  {R H : Finset ℕ} {qs : Finset ℕ+}

theorem sum_corrected_eq (q : ℕ+) (S : Finset Cell) (L : Finset ι)
    (a : Row → ℂ) (z : ι → Cell → ℂ) (b a₀ : ι → ℤ) :
    (∑ i ∈ L, corrected R H A (B*f*q) S f q (b i) (a₀ i) a (z i)) =
      first R H A (B*f*q) S (quotient ((f:ℕ)*(q:ℕ))) a
        (fun p j => ∑ i ∈ L, external f q (b i) (a₀ i) (z i) p j) := by
  have dvd : (f:ℕ) * (q:ℕ) ∣ ((B*f*q:ℕ+):ℕ) := by
    rw [PNat.mul_coe,PNat.mul_coe,mul_assoc]
    exact dvd_mul_left _ _
  simp_rw [corrected_eq dvd]
  unfold first
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [sum_comm]
  simp only [sum_mul]

theorem Scales.labels (p : Scales w θ ρ s m r h A (auxScale B f d) D C)
    (a₁ : Upper M (slack w)) (z₀ : Upper N (slack w - freqLog θ ρ s m))
    (d₀ : Upper (d:ℝ) (θ+slack w)) (f₀ : Upper (f:ℝ) (slack w))
    (rows : R ⊆ Ico r (2*r)) (freq : H ⊆ Ioc 0 h) (hd : dyadic d qs)
    (S : ℕ+ → Finset Cell) (L : ℕ+ → Finset ι)
    (a : ℕ+ → Row → ℂ) (z : ℕ+ → ι → Cell → ℂ) (b a₀ : ℕ+ → ι → ℤ)
    (ha : ∀ q ∈ qs, ∀ t ∈ R ×ˢ H, ‖a q t‖ ≤ M)
    (hz : ∀ q ∈ qs, ∀ y ∈ S q, (∑ i ∈ L q, ‖z q i y‖) ≤ N)
    (inside : ∀ q ∈ qs, Inside D C (S q)) :
    ‖∑ q ∈ qs, ∑ i ∈ L q, corrected R H A (B*f*q) (S q) f q (b q i) (a₀ q i)
      (a q) (z q i)‖ ≤ exp (0.999*w) := by
  simp_rw [sum_corrected_eq]
  apply p.weighted a₁ z₀ d₀ f₀ rows freq hd S a _ ha _ inside
  intro q hq y hy j
  apply (norm_sum_le _ _).trans
  apply le_trans _ (hz q hq y hy)
  apply sum_le_sum
  intro i _
  rw [external,norm_mul,norm_mul]
  exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fromClass_norm _ _ _ _)).trans
    (mul_le_of_le_one_right (norm_nonneg _) (fromClass_norm _ _ _ _))

#print axioms sum_corrected_eq
#print axioms Scales.labels
end Gap287.G41.Smooth
end
