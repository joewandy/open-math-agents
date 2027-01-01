import G41DoubleAtlas

/-! Conditional column estimate from the labelled determinant sheets.
Only raw slot data, a genuine signed-sheet bound and the explicit scalar
price remain on the nonzero side of the first square. -/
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


universe r₁ r₂ u₁
variable {B₁ : Type r₁} {B₂ : Type r₂} {Bucket : Type u₁}
  {s : I → ℕ} {A : Type a₀} {B : Type b₀}

namespace Rates
open Real
variable {v₀ S R X₁ X₂ Y₁ Y₂ L₁ L₂ K₁ K₂ Q T V : ℝ} {F U m₁ m₂ : ℕ}
  {γ : ℕ → ℂ} {ω : ℤ → ℂ}

theorem ofSlots (v : Height v₀) (m : 1 ≤ M)
    (g : layout (window m) f v₀ S R F U)
    (su : ∀ i ∈ f.outside, (g.shared i:ℝ) ≤ weights v₀*S)
    (s : prepared v₀ S F U N γ)
    (sn : S*tolerance v₀ ≤ N) (qm : S*R*guard v₀ ≤ M) (mu : M ≤ exp (3*v₀))
    (nl : log N ≤ 2*v₀) (targets : Targets g)
    (h : Hits (window m) f N (weights v₀) (truncate (cutoff v₀) γ))
    (b : I → ℕ → ℂ) (support : ∀ i ∈ f.outside, ∀ u ∈ Icc 0 (window m).Y,
      b i u ≠ 0 → M ≤ u ∧ (u:ℝ) ≤ 4*M)
    (e : ∀ i ∈ f.outside, (∑ u ∈ Icc 0 (window m).Y, ‖b i u‖ ^ 2) ≤ M*weights v₀)
    (a : |(α:ℝ)| ≤ exp (v₀^(0.1:ℝ)))
    (p : Plans f α A₁ B₁ A₂ B₂)
    (first : p.left.Size X₁ Y₁ L₁ K₁ m₁)
    (second : p.right.Size X₂ Y₂ L₂ K₂ m₂)
    (qp : 0 ≤ Q) (hq : ∀ i ∈ f.outside, (p.q i:ℝ) ≤ Q)
    (grid : Atlas Bucket) (ok : p.Fits grid (discard v₀) N (truncate (cutoff v₀) γ) V)
    (taper : Taper (height v₀ S R M) ω)
    (signed : ∀ G : ℤ → ℂ, SmoothFactor (height v₀ S R M) (smoothScale v₀) G →
      ∀ l : ℕ → ℂ, Stages.UnitMask l →
      ∀ C ∈ (Grouping.fresh (p.allocation (discard v₀)) N (3*height v₀ S R M)).powerset,
        (∑ t ∈ p.labels grid (discard v₀) N,
          ((p.sheet grid C t).signed (3*height v₀ S R M) l (fun h => ω h * G h)).re) ≤ T)
    (price : panelCharge (weights v₀) (cutoff v₀)
      (Plans.firstCost (discard v₀) m₁ m₂ X₁ X₂) Q (Y₁*Y₂)
      (Plans.fibreCost (discard v₀) m₁ m₂ (weights v₀)) V (K₁*K₂) (L₁*L₂) T
      (allowance v₀) (discard v₀) ≤ R^4*(N:ℝ)^2) :
    ‖f.weighted (window m) N (truncate (cutoff v₀) γ) b‖ ≤
      M*N*(Real.sqrt (Real.sqrt (cutoff v₀)))⁻¹ := by
  exact ofPricing v m g su s sn qm mu nl targets h b support e a (p.allocation _) taper
    (p.blueprint _ _) (fun C _ => p.design grid C _ _)
    (p.inventory first second qp hq _ _ _)
    (fun C _ => p.provision grid C g first second ok _) signed price

#print axioms ofSlots
end Rates
end Gap287.G41.Double
