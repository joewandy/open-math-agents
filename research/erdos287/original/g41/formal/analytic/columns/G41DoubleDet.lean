import G41DoubleRows

/-! Input to the determinant estimate after grouping equal exteriors.
This step uses the genuine joint inverse and both auxiliary factors.
A disjointness hypothesis on the two colours is kept explicit. -/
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

namespace Event
variable (t : Event f D N W) (b : Allocation f D α)

theorem nonzero : (t.exterior b).d₁ * (t.exterior b).d₂ ≠ 0 := by
  have a := (t.exteriorBound b).1.trans_lt (t.exteriorBound b).2
  intro e
  rw [Base.R,Base.P,mul_assoc _ (t.exterior b).d₁,e,mul_zero] at a
  exact lt_irrefl _ a

theorem unit : IsCoprime ((t.exterior b).q*(t.exterior b).Δ) (t.row b).a :=
  ((t.strip b).raw t.active t.lp t.h).unitA.symm.of_mul_left_left.of_mul_left_left

theorem denom : (t.row b).a₂*(t.exterior b).c ≠ 0 := by
  let p := t.exterior b
  let j := t.row b
  have e : L p j * p.n = (j.a₂*p.c) * (p.S * A p j * p.d₂) := by
    unfold L Projection.B Base.c
    ring
  have h : L p j * p.n ≠ 0 := (t.supplies b).2.1.nz
  rw [e] at h
  exact (mul_ne_zero_iff.mp h).1

end Event

namespace Grouping
variable (a : Grouping z N W K)
variable {k : K} {t u : Event f D N W} {s : Projection.Split}

theorem determinant (ht : t ∈ a.fibre k) (hu : u ∈ a.fibre k)
    (e : Factors s (t.row z) (u.row z)) :
    let p := a.plane k
    let i := t.row z
    let j := u.row z
    i.h*j.a - j.h*i.a = p.d₁*p.d₂*s.G*s.det i j ∧
      p.q*p.Δ ∣ s.det i j ∧ s.F*i.h-s.E*j.h = s.det i j*(p.d₁*p.d₂) := by
  have e₁ := t.kept z
  have e₂ := u.kept z
  have e₃ := t.nonzero z
  have unit := t.unit z
  rw [a.planeEq ht] at e₁ e₃ unit
  rw [a.planeEq hu] at e₂
  rw [(pieces e).1] at unit
  exact Bridge.quotientAfter e₁ e₂ e e₃ unit.of_mul_right_left

theorem joint (ht : t ∈ a.fibre k) (hu : u ∈ a.fibre k)
    (e : Factors s (t.row z) (u.row z)) (hc : IsCoprime (s.U (a.plane k)) s.V) :
    wave (t.inner z-u.inner z) =
      wave (jointWave (a.plane k) (t.row z) (u.row z) s) := by
  have h₁ := (t.supplies z).2.2
  have h₂ := (u.supplies z).2.2
  have h₃ := t.denom z
  rw [a.planeEq ht] at h₁ h₃
  rw [a.planeEq hu] at h₂
  rw [Event.inner,Event.inner,a.planeEq ht,a.planeEq hu]
  exact pairWave e hc h₃ h₁ h₂

#print axioms determinant
#print axioms joint
end Grouping
end Gap287.G41.Double
