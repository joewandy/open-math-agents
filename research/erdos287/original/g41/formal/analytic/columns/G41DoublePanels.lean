import G41DoubleLoad
import G41DoubleSmoothReturn

/-! The complete signed return from product-labelled independent
panels. All remaining hypotheses at the second square are ordinary
arithmetic, range checks and prices for explicit finite determinant sums. -/
noncomputable section
namespace Gap287.G41.Double
open Finset MeasureTheory Erdos287 Erdos287.PairPrimeMoment Erdos287.RatioAverage
open scoped Classical SchwartzMap FourierTransform
attribute [local instance] lcmNeZero
set_option maxHeartbeats 1800000

open Gap287.G41.Projection
universe u v o₀ a₀ b₀ k₀
variable {I : Type u} {J : Type v} {O : Type o₀} {A₁ : Type a₀} {A₂ : Type b₀}
    {Label : Type k₀} {f : Family I J} {D N : ℕ} {W M : ℝ} {α : ℤ}
    {z : Allocation f D α} {β : ℕ → ℂ} {C : Finset ℕ}

variable {b : Blueprint z N O A₁ A₂}

namespace Rates
open Real
variable {v₀ S R L V E : ℝ} {F U : ℕ} {γ : ℕ → ℂ} {ω : ℤ → ℂ}

theorem ofPanels (v : Height v₀) (m : 1 ≤ M)
    (g : layout (window m) f v₀ S R F U)
    (su : ∀ i ∈ f.outside, (g.shared i:ℝ) ≤ weights v₀*S)
    (s : prepared v₀ S F U N γ)
    (sn : S*tolerance v₀ ≤ N) (qm : S*R*guard v₀ ≤ M) (mu : M ≤ exp (3*v₀))
    (nl : log N ≤ 2*v₀) (A : Targets g)
    (h : Hits (window m) f N (weights v₀) (truncate (cutoff v₀) γ))
    (b : I → ℕ → ℂ) (support : ∀ i ∈ f.outside, ∀ u ∈ Icc 0 (window m).Y,
      b i u ≠ 0 → M ≤ u ∧ (u:ℝ) ≤ 4*M)
    (e : ∀ i ∈ f.outside, (∑ u ∈ Icc 0 (window m).Y, ‖b i u‖ ^ 2) ≤ M*weights v₀)
    (a : |(α:ℝ)| ≤ exp (v₀^(0.1:ℝ)))
    (plan : Allocation f (discard v₀) α)
    (taper : Taper (height v₀ S R M) ω)
    (assign : Blueprint plan N O A₁ A₂)
    (d : ∀ C ∈ (Grouping.fresh plan N (3*height v₀ S R M)).powerset,
      Design assign C Label)
    (geo : ∀ C, ∀ hc : C ∈ (Grouping.fresh plan N (3*height v₀ S R M)).powerset,
      (d C hc).Geometry M (truncate (cutoff v₀) γ) (3*height v₀ S R M) L V E)
    (prices : ∀ G : ℤ → ℂ, SmoothFactor (height v₀ S R M) (smoothScale v₀) G →
      ∀ l : ℕ → ℂ, Stages.UnitMask l →
      ∀ C, ∀ hc : C ∈ (Grouping.fresh plan N (3*height v₀ S R M)).powerset,
        ((assign.groups (3*height v₀ S R M)).outer.card:ℝ) *
          ((L*V*E^2) * ∑ j ∈ (d C hc).labels,
            (((d C hc).panel j).charged.signed (3*height v₀ S R M) l (fun h => ω h * G h)).re) ≤
          (target v₀ M S N)^2) :
    ‖f.weighted (window m) N (truncate (cutoff v₀) γ) b‖ ≤
      M*N*(Real.sqrt (Real.sqrt (cutoff v₀)))⁻¹ := by
  apply ofSmoothRectangles v m g su s sn qm mu nl A h b support e a plan taper
    (assign.groups _) (assign.sameGcd _) (fun C hc => (geo C hc).template)
  intro G hg l hl C hc
  rw [(geo C hc).cost]
  exact prices G hg l hl C hc

#print axioms ofPanels
end Rates
end Gap287.G41.Double
