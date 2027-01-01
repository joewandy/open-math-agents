import G41DoubleSplit
import G41DoubleApplied

/-! A single signed determinant sum is sufficient on each fresh
colour assignment. Coefficients and multiplicities are unchanged apart
from the explicit inverse selection probability. -/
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

namespace Grouping
variable (a : Grouping z N W K)

def palette (z : Allocation f D α) (N : ℕ) (W : ℝ) : Finset ℕ :=
  univ.biUnion fun t : Event f D N W => t.red z ∪ t.blue z

def component (z : Allocation f D α) (w : Window) (β : ℕ → ℂ) (C : Finset ℕ)
    (t : Event f D N W) :=
  Colour.applyWeight (t.red z) (t.blue z) C (t.amplitudeAt w β)

def trace (w : Window) (β : ℕ → ℂ) (C : Finset ℕ) : ℂ :=
  ∑ k ∈ a.outer, ∑ t ∈ a.fibre k, ∑ u ∈ a.fibre k,
    component z w β C t * star (component z w β C u) *
      wave (jointWave (a.plane k) (t.row z) (u.row z) (t.parts u z))

theorem colourIdentity (w : Window) (β : ℕ → ℂ) (C : Finset ℕ) :
    a.dispersion (component z w β C) = a.trace w β C := by
  unfold dispersion trace
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro t ht
  apply sum_congr rfl
  intro u hu
  by_cases m : t.allowed z C
  · by_cases n : u.allowed z C
    · rw [a.joint ht hu (t.factors u z) (a.clear ht hu m n)]
    have h : component z w β C u = 0 := ite_eq_right n
    rw [h,star_zero,mul_zero,zero_mul,zero_mul]
  have h : component z w β C t = 0 := ite_eq_right m
  rw [h,zero_mul,zero_mul,zero_mul]

theorem price (w : Window) (β : ℕ → ℂ) {T : ℝ} (tp : 0 ≤ T)
    (bound : ∀ C ∈ (palette z N W).powerset, (a.outer.card:ℝ) * (a.trace w β C).re ≤ T^2) :
    ‖projectedSum w f D N W α β‖ ≤ T := by
  let amp := fun t : Event f D N W => t.amplitudeAt w β
  let kernel := fun t : Event f D N W =>
    wave (outside (t.exterior z)) * wave (t.inner z)
  have e : projectedSum w f D N W α β = ∑ t : Event f D N W, amp t * kernel t := by
    rw [z.sum]
    apply sum_congr rfl
    intro t _
    unfold amp kernel
    ring
  rw [e]
  apply Colour.restoreBound univ (fun t : Event f D N W => t.red z)
    (fun t : Event f D N W => t.blue z) (palette z N W) _ _ amp kernel
  · intro C hc
    have h : (∑ t : Event f D N W,
        Colour.applyWeight (t.red z) (t.blue z) C (amp t) * kernel t) =
        a.sum (component z w β C) := by
      rw [a.split]
      apply sum_congr rfl
      intro t _
      unfold kernel component amp
      ring
    rw [h]
    apply le_of_sq_le_sq _ tp
    apply (a.cauchy _).trans
    rw [a.colourIdentity]
    exact bound C hc
  · intro t ht p hp
    exact mem_biUnion.mpr ⟨t,ht,hp⟩
  exact fun t _ => t.disjoint z

#print axioms colourIdentity
#print axioms price
end Grouping

open Real
namespace Rates
variable {v₀ M : ℝ}

theorem ofDeterminants (v : Height v₀) (m : 1 ≤ M)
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
    (groups : Grouping plan N (height v₀ S R M) K)
    (traces : ∀ C ∈ (Grouping.palette plan N (height v₀ S R M)).powerset,
      (groups.outer.card:ℝ) * (groups.trace (window m) (truncate (cutoff v₀) γ) C).re ≤
        (reference N M S * (1/(2*cutoff v₀)))^2) :
    ‖f.weighted (window m) N (truncate (cutoff v₀) γ) b‖ ≤
      M*N*(Real.sqrt (Real.sqrt (cutoff v₀)))⁻¹ := by
  apply applied v m g su s sn qm mu nl A h b support e a
  apply groups.price _ _ _ traces
  have p := g.spos
  have q := zero_lt_one.trans_le (cutoffOne v)
  unfold reference
  positivity

#print axioms ofDeterminants
end Rates
end Gap287.G41.Double
