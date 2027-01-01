import G41DoubleScale
import G41DoubleSignal
import G41DoubleInput
import G41DoubleSupport
import G41DoubleWindow

/-! Return from the genuinely nonzero, coprime-short expression to the
original centred weighted sum on an arbitrary separated rectangle. -/
noncomputable section
namespace Gap287.G41.Double
open Finset MeasureTheory Erdos287 Erdos287.PairPrimeMoment Erdos287.RatioAverage
open scoped Classical SchwartzMap FourierTransform
attribute [local instance] lcmNeZero
set_option maxHeartbeats 1800000

universe u v
variable {I : Type u} {J : Type v} {w : Window} {f : Family I J}
  {D F H U N Rc : ℕ} {P S R B ε κ : ℝ} {β γ : ℕ → ℂ}

variable {W : ℝ}

/-- The frequency terms needed by the next square. The two copies retain
their own full target values at every prime of the moving intersection. -/
def spectral (w : Window) (f : Family I J) (D N : ℕ) (W : ℝ) (β : ℕ → ℂ) :=
  f.collect (moving w D N W β)

theorem remainderEq (w : Window) (f : Family I J) (D N : ℕ) (W : ℝ) (β : ℕ → ℂ) :
    remainder w f D N W β = spectral w f D N W β := by
  simp only [remainder,spectral,Family.collect,movingEq]

namespace Layout
variable (g : Layout w f D F H U P S R)
include g

theorem firstDifference (s : Short F Rc H U N P B ε κ β γ) (ln : 1+Real.log N ≤ P)
    (c : Cutoff w f W) (A : Targets g) (h : Hits w f N P β) :
    ‖f.square w N β - spectral w f D N W β‖ ≤
      reference N w.M S * relative D N Rc H w.M P S R B ε κ := by
  rw [← remainderEq]
  exact g.relativeBound s ln c A h

theorem ofSpectrum (s : Short F Rc H U N P B ε κ β γ) (ln : 1+Real.log N ≤ P)
    (c : Cutoff w f W) (A : Targets g) (h : Hits w f N P β)
    (α : I → ℕ → ℂ) (on : ∀ i ∈ f.outside, ∀ u ∈ Icc 0 w.Y, α i u ≠ 0 → w.ψ u = 1)
    {Λ Z : ℝ} (energy : f.energy w α ≤ w.M*S*Λ)
    (nonzero : ‖spectral w f D N W β‖ ≤ reference N w.M S * Z) :
    ‖f.weighted w N β α‖ ^ 2 ≤
      (w.M*N)^2 * (Λ * (Z + relative D N Rc H w.M P S R B ε κ)) := by
  rw [← remainderEq] at nonzero
  exact g.returnBound s ln c A h α on energy nonzero

theorem charge (s : Short F Rc H U N P B ε κ β γ) (ln : 1+Real.log N ≤ P)
    (c : Cutoff w f W) (A : Targets g) (h : Hits w f N P β)
    (α : I → ℕ → ℂ) (on : ∀ i ∈ f.outside, ∀ u ∈ Icc 0 w.Y, α i u ≠ 0 → w.ψ u = 1)
    {Λ Z E : ℝ} (energy : f.energy w α ≤ w.M*S*Λ)
    (nonzero : ‖spectral w f D N W β‖ ≤ reference N w.M S * Z)
    (ep : 0 ≤ E) (cost : Λ * (Z + relative D N Rc H w.M P S R B ε κ) ≤ E^2) :
    ‖f.weighted w N β α‖ ≤ w.M*N*E := by
  have mp := w.mp
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  exact (g.ofSpectrum s ln c A h α on energy nonzero).trans
    (mul_le_mul_of_nonneg_left cost (sq_nonneg _))

theorem active (i : Index I J) (hi : i ∈ f.indices) {d l r : ℕ}
    (a : Active D (f.fst i) (f.snd i) d l r) :
    d.Coprime (period (f.fst i) (f.snd i)) ∧ Match (f.fst i) (f.snd i) l r ∧
    r ≡ l [MOD g.shared i.1] ∧
    (f.fst i).c*r ≡ (f.snd i).c*l [MOD g.shared i.1 * delta (f.fst i) (f.snd i)] := by
  refine ⟨a.reduced.1,a.reduced.2,?_⟩
  rw [← show (f.fst i).s = g.shared i.1 from
    (g.valid _ (f.mem.mp hi).1 _ (f.mem.mp hi).2.1).1]
  exact a.intersection (g.same hi) (g.sameClass hi)

#print axioms firstDifference
#print axioms ofSpectrum
#print axioms charge
#print axioms active
end Layout
end Gap287.G41.Double
