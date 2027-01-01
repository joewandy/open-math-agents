import G41DoubleCanonical
import G41DoublePrice

/-! The first square on the explicit G41 window and first frequency range.
The lower length R is for the complete moving product, so it includes the
column-specific auxiliary modulus. -/
noncomputable section
namespace Gap287.G41.Double
open Finset MeasureTheory Erdos287 Erdos287.PairPrimeMoment Erdos287.RatioAverage
open scoped Classical SchwartzMap FourierTransform
attribute [local instance] lcmNeZero
set_option maxHeartbeats 1800000

open Real
namespace Rates
universe u v
variable {I : Type u} {J : Type v} {w : Window} {f : Family I J}
  {D F H U N Rc : ℕ} {P S R B ε κ : ℝ} {β γ : ℕ → ℂ}

variable {v₀ M : ℝ} {α : ℤ}

abbrev window (m : 1 ≤ M) := phiWindow orderMin m

def actualCutoff (v : Height v₀) (m : 1 ≤ M)
    (g : layout (window m) f v₀ S R F U)
    (su : ∀ i ∈ f.outside, (g.shared i:ℝ) ≤ weights v₀*S)
    (qm : S*R*guard v₀ ≤ M) (mu : M ≤ exp (3*v₀)) :
    Cutoff (window m) f (height v₀ S R M) :=
  firstCutoff orderMin m g (le_refl _) v.one mu
    (heightPos _ g.spos g.rpos (zero_lt_one.trans_le m))
    (heightUpper v g.sp g.rpos (zero_lt_one.trans_le m) qm mu)
    (exp_pos _).le (ratioCost v)
    (fun i hi => heightRatio v g.spos g.rpos (zero_lt_one.trans_le m) (su i hi) g.upper)

theorem applied (v : Height v₀) (m : 1 ≤ M)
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
    (nonzero : ‖projectedSum (window m) f (discard v₀) N (height v₀ S R M) α
      (truncate (cutoff v₀) γ)‖ ≤ reference N M S * (1/(2*cutoff v₀))) :
    ‖f.weighted (window m) N (truncate (cutoff v₀) γ) b‖ ≤
      M*N*(Real.sqrt (Real.sqrt (cutoff v₀)))⁻¹ := by
  have q := (mul_le_mul_of_nonneg_left (guardWeak v)
    (mul_nonneg g.spos.le g.rpos.le)).trans qm
  exact projectedResult v g s sn q nl (actualCutoff v m g su qm mu) A h b
    (phiWindowOn orderMin m support) e a
    (heightBound v g.spos g.rpos (zero_lt_one.trans_le m) qm) nonzero

#print axioms actualCutoff
#print axioms applied
end Rates
end Gap287.G41.Double
