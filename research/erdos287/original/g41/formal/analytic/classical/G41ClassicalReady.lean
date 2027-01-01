import G41ClassicalAllowance
import G41ClassicalSmooth

/-! Type I with every arithmetic and spectral cost discharged. The inputs
are the separated scales, supports and coefficient norms. Here θ, ρ, s, m
are logarithms. Domain.fromExponents takes the usual exponents instead. -/
noncomputable section
namespace Gap287.G41.Smooth
open Real Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {w θ ρ s m D C M N : ℝ} {r h d : ℕ} {A : ℤ} {f B : ℕ+}
  {R H : Finset ℕ} {qs : Finset ℕ+}

variable (p : Scales w θ ρ s m r h A (auxScale B f d) D C)
    (a₁ : Upper M (slack w)) (z₀ : Upper N (slack w - freqLog θ ρ s m))
    (d₀ : Upper (d:ℝ) (θ+slack w)) (f₀ : Upper (f:ℝ) (slack w))
    (rows : R ⊆ Ico r (2*r)) (freq : H ⊆ Ioc 0 h) (hd : dyadic d qs)
include p a₁ z₀ d₀ f₀ rows freq hd

/-- The completed quadratic form with the full prefactor. Even the
q-sum of the individual norms of the completed forms is paid. -/
theorem Scales.completed (a : ℕ+ → Row → ℂ)
    (ha : ∀ q ∈ qs, ∀ t ∈ R ×ˢ H, ‖a q t‖ ≤ M) :
    (d:ℝ) * (42*C*D) * ((f:ℝ)*(2*d)) * N^2 *
      (∑ q ∈ qs, ‖paired R H A (B*f*q) (quotient ((f:ℕ)*(q:ℕ))) (a q) D C‖) ≤
        exp (1.998*w) := by
  let cost := budget r h A (allowance w) M eps (capX w) (auxScale B f d) D C (allowance w)
  have b := p.fit.box rows freq
  have hi : (∑ q ∈ qs, ‖paired R H A (B*f*q) (quotient ((f:ℕ)*(q:ℕ))) (a q) D C‖) ≤
      (d:ℝ) * cost := by
    calc
      _ ≤ ∑ _q ∈ qs, cost :=
        sum_le_sum fun q hq => (paired_bound b (quotient ((f:ℕ)*(q:ℕ))) (a q) (ha q hq)
          (hd.mem B f hq) p.fit.guard).trans (total_le b.pos p.fit.guard)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hd.card (p.fit.budget a₁).nn
  have cp := zero_lt_one.trans_le p.freeC
  have dp := zero_lt_one.trans_le p.freeD
  apply le_trans (mul_le_mul_of_nonneg_left hi (by positivity))
  apply le_trans _ (p.fit.paid a₁ z₀ d₀ f₀).le
  unfold cost
  exact le_of_eq (by ring)

/-- The first square on the original support. The j-sum includes zero. -/
theorem Scales.square (S : ℕ+ → Finset Cell) (a : ℕ+ → Row → ℂ)
    (ha : ∀ q ∈ qs, ∀ t ∈ R ×ˢ H, ‖a q t‖ ≤ M)
    (inside : ∀ q ∈ qs, Inside D C (S q)) :
    (d:ℝ) * (42*C*D) * ((f:ℝ)*(2*d)) * N^2 *
      (∑ q ∈ qs, ∑ i ∈ S q, ∑ j : ZMod ((f:ℕ)*(q:ℕ)),
        ‖row R H A (B*f*q) (quotient ((f:ℕ)*(q:ℕ))) (a q) i j‖^2) ≤
      exp (1.998*w) := by
  have cp := zero_lt_one.trans_le p.freeC
  have dp := zero_lt_one.trans_le p.freeD
  apply le_trans _ (p.completed a₁ z₀ d₀ f₀ rows freq hd a ha)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact sum_le_sum fun q hq => majorant (p.fit.box rows freq) (B*f*q)
    (quotient ((f:ℕ)*(q:ℕ))) (a q) dp cp (inside q hq)

/-- Weighted outer residue classes after the two corrections are combined. -/
theorem Scales.weighted (S : ℕ+ → Finset Cell) (a : ℕ+ → Row → ℂ)
    (z : (q : ℕ+) → Cell → ZMod ((f:ℕ)*(q:ℕ)) → ℂ)
    (ha : ∀ q ∈ qs, ∀ t ∈ R ×ˢ H, ‖a q t‖ ≤ M)
    (hz : ∀ q ∈ qs, ∀ i ∈ S q, ∀ j, ‖z q i j‖ ≤ N)
    (inside : ∀ q ∈ qs, Inside D C (S q)) :
    ‖∑ q ∈ qs, first R H A (B*f*q) (S q) (quotient ((f:ℕ)*(q:ℕ))) (a q) (z q)‖ ≤
      exp (0.999*w) :=
  weighted_saving p.fit a₁ z₀ d₀ f₀ rows freq hd S a z ha hz inside

/-- The three inverse phases before combining the two corrections. -/
theorem Scales.phases (S : ℕ+ → Finset Cell) (a : ℕ+ → Row → ℂ) (z : ℕ+ → Cell → ℂ)
    (aux : ℕ+ → ℤ) (a₀ : ℤ)
    (ha : ∀ q ∈ qs, ∀ t ∈ R ×ˢ H, ‖a q t‖ ≤ M)
    (hz : ∀ q ∈ qs, ∀ i ∈ S q, ‖z q i‖ ≤ N)
    (inside : ∀ q ∈ qs, Inside D C (S q)) :
    ‖∑ q ∈ qs, corrected R H A (B*f*q) (S q) f q (aux q) a₀ (a q) (z q)‖ ≤
      exp (0.999*w) :=
  corrected_saving p.fit a₁ z₀ d₀ f₀ rows freq hd S a z aux a₀ ha hz inside

#print axioms Scales.completed
#print axioms Scales.square
#print axioms Scales.weighted
#print axioms Scales.phases
end Gap287.G41.Smooth
end
