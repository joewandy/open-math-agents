import G41DoubleDomain
import G41DoubleTemplate

/-! Return from the complete signed rectangular determinant sums with a
single h-only smooth multiplier and a single mask on the inner product
to the weighted two-column sum. -/
noncomputable section
namespace Gap287.G41.Double
open Finset MeasureTheory Erdos287 Erdos287.PairPrimeMoment Erdos287.RatioAverage
open scoped Classical SchwartzMap FourierTransform
attribute [local instance] lcmNeZero
set_option maxHeartbeats 1800000

open Gap287.G41.Projection
universe u v
variable {I : Type u} {J : Type v} {w : Window} {f : Family I J}
  {D F H U N Rc : ℕ} {P S R B ε κ : ℝ} {β γ : ℕ → ℂ}

universe κ₀
variable {W : ℝ} {α : ℤ} {K : Type κ₀} {z : Allocation f D α}
universe a₀ b₀
variable {Label : Type a₀} {SlotId : Type b₀}
variable {M : ℝ} {ω G : ℤ → ℂ} {L₀ R₀ : ℕ → ℂ}


namespace Rates
open Real
variable {v₀ : ℝ}

theorem ofSmoothRectangles (v : Height v₀) (m : 1 ≤ M)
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
    (groups : Grouping plan N (3*height v₀ S R M) K)
    (gc : groups.KeepsGcd)
    (d : ∀ C ∈ (Grouping.fresh plan N (3*height v₀ S R M)).powerset,
      Template groups M (truncate (cutoff v₀) γ) C Label SlotId)
    (prices : ∀ G : ℤ → ℂ, SmoothFactor (height v₀ S R M) (smoothScale v₀) G →
      ∀ l : ℕ → ℂ, Stages.UnitMask l →
      ∀ C, ∀ hc : C ∈ (Grouping.fresh plan N (3*height v₀ S R M)).powerset,
        (d C hc).cost l (fun h => ω h * G h) ≤ (target v₀ M S N)^2) :
    ‖f.weighted (window m) N (truncate (cutoff v₀) γ) b‖ ≤
      M*N*(Real.sqrt (Real.sqrt (cutoff v₀)))⁻¹ := by
  apply applied v m g su s sn qm mu nl A h b support e a
  apply ofTaper v g (actualCutoff v m g su qm mu) taper s qm
  apply separated v m g mu plan
  exact groups.uniform gc d ω (targetNonneg v (zero_lt_one.trans_le m) g.spos N) prices

#print axioms ofSmoothRectangles
end Rates
end Gap287.G41.Double
