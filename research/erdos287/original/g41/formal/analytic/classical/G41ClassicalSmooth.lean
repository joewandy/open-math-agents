import G41ClassicalSaving
import G41ClassicalAux

/-! A power saving after the first separation on the prescribed
G41 logarithmic domain. This addresses the positive-frequency calculation
for one sign and its signed variants by changing all phase numerators. -/
noncomputable section
namespace Gap287.G41.Smooth
open Real Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {w θ ρ s m D C K M N : ℝ} {r h d : ℕ} {A : ℤ} {f B : ℕ+}
  {R H : Finset ℕ} {qs : Finset ℕ+}

theorem saving (p : Fit w θ ρ s m r h A (auxScale B f d) D C K)
    (a : Upper M (slack w)) (z : Upper N (slack w - freqLog θ ρ s m))
    (d₀ : Upper (d:ℝ) (θ+slack w)) (f₀ : Upper (f:ℝ) (slack w))
    {v : ℂ} (b : ‖v‖^2 ≤ (d:ℝ)^2 * (42*C*D) * ((f:ℝ)*(2*d)) * N^2 *
      budget r h A K M eps (capX w) (auxScale B f d) D C K) :
    ‖v‖ ≤ exp (0.999*w) := by
  apply le_of_sq_le_sq _ (exp_pos _).le
  rw [← exp_nat_mul]
  have e : ((2:ℕ):ℝ)*(0.999*w) = 1.998*w := by push_cast; ring
  rw [e]
  exact b.trans (p.paid a z d₀ f₀).le

/-- In the application z may include the whole linear combination of auxiliary
labels and the fixed phases. The same h/r residue is retained for all of them. -/
theorem weighted_saving (p : Fit w θ ρ s m r h A (auxScale B f d) D C K)
    (a₀ : Upper M (slack w)) (z₀ : Upper N (slack w - freqLog θ ρ s m))
    (d₀ : Upper (d:ℝ) (θ+slack w)) (f₀ : Upper (f:ℝ) (slack w))
    (rows : R ⊆ Ico r (2*r)) (freq : H ⊆ Ioc 0 h) (hd : dyadic d qs)
    (S : ℕ+ → Finset Cell) (a : ℕ+ → Row → ℂ)
    (z : (q : ℕ+) → Cell → ZMod ((f:ℕ)*(q:ℕ)) → ℂ)
    (ha : ∀ q ∈ qs, ∀ t ∈ R ×ˢ H, ‖a q t‖ ≤ M)
    (hz : ∀ q ∈ qs, ∀ i ∈ S q, ∀ j, ‖z q i j‖ ≤ N)
    (inside : ∀ q ∈ qs, Inside D C (S q)) :
    ‖∑ q ∈ qs, first R H A (B*f*q) (S q) (quotient ((f:ℕ)*(q:ℕ))) (a q) (z q)‖ ≤
      exp (0.999*w) :=
  saving p a₀ z₀ d₀ f₀ (weighted (p.box rows freq) hd B f S a z ha hz p.guard inside)

/-- The same saving on the explicit three phases with b and a₀.
The nonunit masks are part of the kernels. No spectral estimate is assumed. -/
theorem corrected_saving (p : Fit w θ ρ s m r h A (auxScale B f d) D C K)
    (a₁ : Upper M (slack w)) (z₀ : Upper N (slack w - freqLog θ ρ s m))
    (d₀ : Upper (d:ℝ) (θ+slack w)) (f₀ : Upper (f:ℝ) (slack w))
    (rows : R ⊆ Ico r (2*r)) (freq : H ⊆ Ioc 0 h) (hd : dyadic d qs)
    (S : ℕ+ → Finset Cell) (a : ℕ+ → Row → ℂ) (z : ℕ+ → Cell → ℂ)
    (aux : ℕ+ → ℤ) (a₀ : ℤ)
    (ha : ∀ q ∈ qs, ∀ t ∈ R ×ˢ H, ‖a q t‖ ≤ M)
    (hz : ∀ q ∈ qs, ∀ i ∈ S q, ‖z q i‖ ≤ N)
    (inside : ∀ q ∈ qs, Inside D C (S q)) :
    ‖∑ q ∈ qs, corrected R H A (B*f*q) (S q) f q (aux q) a₀ (a q) (z q)‖ ≤
      exp (0.999*w) :=
  saving p a₁ z₀ d₀ f₀
    (corrected_family (p.box rows freq) hd B f S a z aux a₀ ha hz p.guard inside)

#print axioms saving
#print axioms weighted_saving
#print axioms corrected_saving
end Gap287.G41.Smooth
end
