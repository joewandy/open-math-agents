import G41DoubleTwist
import G41DoubleFresh

/-! A single coefficient template per colouring suffices for all smooth
frequency multipliers and all bounded masks of the chosen product. The
other bounded mask is dropped on the exterior by Cauchy. -/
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


def baseColour (z : Allocation f D α) (M : ℝ) (β : ℕ → ℂ) (C : Finset ℕ)
    (t : Event f D N W) :=
  Colour.applyWeight (t.yes z) (t.no z) C (t.bare M β)

structure Template (a : Grouping z N W K) (M : ℝ) (β : ℕ → ℂ)
    (C : Finset ℕ) (Label : Type a₀) (SlotId : Type b₀) where
  e : Envelope K Label SlotId
  P : ℝ
  r : Representation a (baseColour z M β C) e
  sameH : r.PreservesH
  inside : ∀ k ∈ a.outer, e.loc k ∈ e.sites
  overlap : ∀ x ∈ e.sites, e.load a.outer x ≤ P*e.major x

namespace Template
variable {a : Grouping z N W K} {C : Finset ℕ}
    (d : Template a M β C Label SlotId)

/-- The mass only needs an inner product mask and the frequency window H. -/
def cost (l : ℕ → ℂ) (H : ℤ → ℂ) :=
  (a.outer.card:ℝ) * (d.P * (d.e.twist l H).mass)

theorem estimate (gc : a.KeepsGcd) (l r : ℕ → ℂ) (hr : Stages.UnitMask r)
    (H : ℤ → ℂ) :
    ‖a.sum (fun t => modulated z (baseColour z M β C) l H t * r (t.external z))‖^2 ≤
      d.cost l H :=
  (a.removeOuter gc _ r hr).trans
    (mul_le_mul_of_nonneg_left (d.r.twistEstimate d.sameH l H d.P d.inside d.overlap)
      (Nat.cast_nonneg _))

#print axioms estimate
end Template

namespace Grouping
variable (a : Grouping z N W K) {T : ℝ}

theorem restoreSmooth (gc : a.KeepsGcd)
    (d : ∀ C ∈ (fresh z N W).powerset, Template a M β C Label SlotId)
    (l r : ℕ → ℂ) (hr : Stages.UnitMask r) (ω G : ℤ → ℂ) (tp : 0 ≤ T)
    (bound : ∀ C, ∀ hc : C ∈ (fresh z N W).powerset,
      (d C hc).cost l (fun h => ω h * G h) ≤ T^2) :
    ‖∑ t : Event f D N W, l (t.product z) * r (t.external z) *
      (t.signed z M β ω * G t.h)‖ ≤ T := by
  let amp := fun t : Event f D N W => t.bare M β
  let V := fun h => ω h * G h
  let kernel := fun t : Event f D N W =>
    wave (outside (t.exterior z)) * wave (t.inner z) * l (t.product z) * r (t.external z) * V t.h
  have eq :
      (∑ t : Event f D N W, l (t.product z) * r (t.external z) *
        (t.signed z M β ω * G t.h)) =
      ∑ t : Event f D N W, amp t * kernel t := by
    apply sum_congr rfl
    intro t _
    unfold amp kernel Event.signed V
    ring
  rw [eq]
  apply Colour.restoreBound univ (fun t : Event f D N W => t.yes z)
    (fun t : Event f D N W => t.no z) (fresh z N W) _ _ amp kernel
  · intro C hc
    have e : (∑ t : Event f D N W,
        Colour.applyWeight (t.yes z) (t.no z) C (amp t) * kernel t) =
        a.sum (fun t => modulated z (baseColour z M β C) l V t * r (t.external z)) := by
      rw [a.split]
      apply sum_congr rfl
      intro t _
      unfold kernel amp modulated baseColour
      ring
    rw [e]
    exact le_of_sq_le_sq (((d C hc).estimate gc l r hr V).trans (bound C hc)) tp
  · intro t ht p hp
    exact mem_biUnion.mpr ⟨t,ht,hp⟩
  exact fun t _ => t.clearTags z

theorem uniform (gc : a.KeepsGcd)
    (d : ∀ C ∈ (fresh z N W).powerset, Template a M β C Label SlotId)
    (ω : ℤ → ℂ) {W₀ U₀ : ℝ} (tp : 0 ≤ T)
    (bound : ∀ G : ℤ → ℂ, SmoothFactor W₀ U₀ G →
      ∀ l : ℕ → ℂ, Stages.UnitMask l →
      ∀ C, ∀ hc : C ∈ (fresh z N W).powerset,
        (d C hc).cost l (fun h => ω h * G h) ≤ T^2) :
    Stages.Uniform (univ : Finset (Event f D N W))
      (fun t => t.product z) (fun t => t.external z) (fun t => t.signed z M β ω)
      (fun t => t.h) W₀ U₀ T := by
  intro G hg l r hl hr
  exact a.restoreSmooth gc d l r hr ω G tp (bound G hg l hl)

#print axioms restoreSmooth
#print axioms uniform
end Grouping
end Gap287.G41.Double
