import G41DoubleEvents
import G41DoubleFree

/-! The second Cauchy step can remember arbitrary extra exterior labels.
The only constraint on the grouping fixes the exterior record on each fibre.
All Fourier and coefficient weights remain visible. -/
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

structure Grouping (z : Allocation f D α) (N : ℕ) (W : ℝ) (K : Type κ₀) where
  key : Event f D N W → K
  plane : K → Base
  eq : ∀ t : Event f D N W, t.exterior z = plane (key t)

namespace Grouping

def canonical (z : Allocation f D α) (N : ℕ) (W : ℝ) : Grouping z N W Base where
  key t := t.exterior z
  plane p := p
  eq _ := rfl

variable (a : Grouping z N W K)

def outer := univ.image a.key

def fibre (k : K) : Finset (Event f D N W) :=
  univ.filter fun t => a.key t = k

def rowSum (weight : Event f D N W → ℂ) (k : K) :=
  ∑ t ∈ a.fibre k, weight t * wave (t.inner z)

def sum (weight : Event f D N W → ℂ) :=
  ∑ k ∈ a.outer, wave (outside (a.plane k)) * a.rowSum weight k

theorem planeEq {k : K} {t : Event f D N W} (ht : t ∈ a.fibre k) :
    t.exterior z = a.plane k :=
  (a.eq _).trans (congrArg a.plane (mem_filter.mp ht).2)

theorem keyMem (t : Event f D N W) : a.key t ∈ a.outer :=
  mem_image.mpr ⟨t,mem_univ _,rfl⟩

theorem split (weight : Event f D N W → ℂ) :
    a.sum weight =
      ∑ t : Event f D N W, wave (outside (t.exterior z)) * (weight t * wave (t.inner z)) := by
  unfold sum rowSum fibre
  simp only [mul_sum,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  simp only [a.eq,mul_ite,mul_zero,sum_ite_eq,(a.keyMem t),ite_true]

theorem exactSum (w : Window) (β : ℕ → ℂ) :
    projectedSum w f D N W α β =
      a.sum (fun t => t.amplitudeAt w β) :=
  (z.sum w N W β).trans (a.split _).symm

def dispersion (weight : Event f D N W → ℂ) :=
  ∑ k ∈ a.outer, ∑ t ∈ a.fibre k, ∑ u ∈ a.fibre k,
    weight t * star (weight u) * wave (t.inner z-u.inner z)

theorem identity (weight : Event f D N W → ℂ) :
    (∑ k ∈ a.outer, ‖a.rowSum weight k‖^2) = (a.dispersion weight).re := by
  rw [dispersion,Complex.re_sum]
  apply sum_congr rfl
  intro k _
  have e := complex_norm_sq (a.rowSum weight k)
  rw [← Complex.ofReal_re (‖a.rowSum weight k‖^2)]
  congr 1
  rw [e,rowSum,star_sum,sum_mul_sum]
  apply sum_congr rfl
  intro t _
  apply sum_congr rfl
  intro u _
  rw [star_mul,← diffWave]
  ring

theorem cauchy (weight : Event f D N W → ℂ) :
    ‖a.sum weight‖^2 ≤ (a.outer.card:ℝ) * (a.dispersion weight).re := by
  rw [← a.identity]
  have h := finite_column_cauchy a.outer
    (fun k => wave (outside (a.plane k))) (a.rowSum weight)
  simpa only [sum,waveNorm,one_pow,sum_const,nsmul_eq_mul,mul_one] using h

theorem estimate (w : Window) (β : ℕ → ℂ) :
    ‖projectedSum w f D N W α β‖^2 ≤
      (a.outer.card:ℝ) * (a.dispersion (fun t => t.amplitudeAt w β)).re := by
  rw [a.exactSum]
  exact a.cauchy _

#print axioms exactSum
#print axioms estimate
end Grouping
end Gap287.G41.Double
