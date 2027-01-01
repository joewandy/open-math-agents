import G41DoubleTaperEvents
import G41DoubleAllow

/-! Instantiate the separation estimate on all retained events at once.
The auxiliary gcd split changes the array, but not the actual period used
in the Fourier transform or in its scale budget. -/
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

namespace Layout
variable (g : Layout w f D F H U P S R)
include g

theorem periodSquare {i : Index I J} (hi : i ∈ f.indices) :
    (period (f.fst i) (f.snd i):ℝ) ≤ w.M^2 := by
  have e := (f.mem.mp hi).1
  have s := g.sp.trans (g.low _ e)
  apply (g.periodUpper hi).trans
  calc
    _ ≤ (g.shared i.1:ℝ)^2*(U:ℝ)^2 :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ s (by decide)) (sq_nonneg _)
    _ ≤ _ := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (g.maxLong _ e) _

end Layout

namespace Rates
open Real
variable {v₀ M : ℝ} {ω : ℤ → ℂ}

abbrev array (f : Family I J) (N : ℕ) (v S R M : ℝ) :=
  Event f (discard v) N (3*height v S R M)

theorem domain (v : Height v₀) (m : 1 ≤ M)
    (g : layout (window m) f v₀ S R F U) (mu : M ≤ exp (3*v₀))
    (N : ℕ) (plan : Allocation f (discard v₀) α) :
    Stages.Domain (univ : Finset (array f N v₀ S R M))
      (fun t => t.product plan) (fun t => t.external plan)
      (bits v₀) M (height v₀ S R M) (smoothScale v₀) (maxScale v₀ S R M) := by
  have s := g.spos
  have r := g.rpos
  have p := zero_lt_one.trans_le m
  refine ⟨p,heightPos _ s r p,room _,by unfold maxScale; positivity,
    differenceScale _ s r p,fun t _ => t.productPos plan,fun t _ => t.externalPos plan,?_,?_⟩
  · intro t _
    rw [t.productExternal]
    exact enoughBits v p mu (g.periodSquare t.mem.1)
  intro t _
  rw [t.productExternal,maxScale,mul_div_assoc,div_eq_mul_inv M]
  exact mul_le_mul_of_nonneg_left (g.lowerInv t.mem.1 t.active.delt) p.le

def target (v M S : ℝ) (N : ℕ) := reference N M S * (1/(4*cutoff v)) / allowance v

theorem targetNonneg (v : Height v₀) (mp : 0 < M) (sp : 0 < S) (N : ℕ) :
    0 ≤ target v₀ M S N := by
  have cp := zero_lt_one.trans_le (cutoffOne v)
  unfold target reference allowance
  positivity

theorem separated (v : Height v₀) (m : 1 ≤ M)
    (g : layout (window m) f v₀ S R F U) (mu : M ≤ exp (3*v₀))
    (plan : Allocation f (discard v₀) α)
    (uniform : Stages.Uniform (univ : Finset (array f N v₀ S R M))
      (fun t => t.product plan) (fun t => t.external plan)
      (fun t => t.signed plan M β ω) (fun t => t.h)
        (height v₀ S R M) (smoothScale v₀) (target v₀ M S N)) :
    ‖taperedSum (window m) f (discard v₀) N (height v₀ S R M) α ω β‖ ≤
      reference N M S * (1/(4*cutoff v₀)) := by
  have p := zero_lt_one.trans_le m
  have tp := targetNonneg v p g.spos N
  have eq : Stages.charge (bits v₀) (height v₀ S R M) (maxScale v₀ S R M) =
      separation v₀ := by
    rw [Stages.charge,mul_assoc _ (height _ _ _ _),combinedScale v₀ g.spos g.rpos p,separation]
  rw [plan.taperedEvents]
  apply ((domain v m g mu N plan).separate uniform tp order).trans
  rw [eq]
  apply (mul_le_mul_of_nonneg_right (allowanceBoth v).1 tp).trans_eq
  unfold target
  exact mul_div_cancel₀ _ (show allowance v₀ ≠ 0 from (exp_pos _).ne')

#print axioms domain
#print axioms separated
end Rates
end Gap287.G41.Double
