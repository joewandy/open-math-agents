import G41DoublePanel
import G41DoubleTemplate

/-! Strip off the last frequency label. The remaining carrier is the
set of admissible, oriented, dilated short pairs at the original indices. -/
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

structure Seed (f : Family I J) (D N : ℕ) where
  i : Index I J
  g : ℕ
  l : ℕ
  r : ℕ
  mem : i ∈ f.indices
  gm : g ∈ Icc 1 D
  lm : l ∈ Icc 1 (N/g)
  rm : r ∈ Icc 1 (N/g)
  active : Active D (f.fst i) (f.snd i) g l r

namespace Event
variable (t : Event f D N W)

def seed : Seed f D N :=
  ⟨t.i,t.g,t.l,t.r,t.mem.1,t.mem.2.1,t.mem.2.2.1,t.mem.2.2.2.1,t.active⟩

theorem hm : t.h ∈ frequencies W := mem_erase.mpr ⟨t.hz,t.mem.2.2.2.2⟩
end Event

namespace Seed
variable (s : Seed f D N) (b : Allocation f D α)

def event {h : ℤ} (hh : h ∈ frequencies W) : Event f D N W :=
  ⟨(s.i,⟨s.g,s.l,s.r,h⟩),by
    refine mem_filter.mpr ⟨?_,s.active,(mem_erase.mp hh).1⟩
    exact mem_product.mpr ⟨s.mem,mem_sigma.mpr ⟨s.gm,mem_product.mpr
      ⟨s.lm,mem_product.mpr ⟨s.rm,(mem_erase.mp hh).2⟩⟩⟩⟩⟩

theorem seed_event {h : ℤ} (hh : h ∈ frequencies W) : (s.event hh).seed = s := rfl

theorem event_seed (t : Event f D N W) : t.seed.event t.hm = t := rfl

theorem seed_ext {t u : Event f D N W} (a : t.seed = u.seed) (b : t.h = u.h) : t = u := by
  apply Subtype.ext
  change ((t.seed.i,⟨t.seed.g,t.seed.l,t.seed.r,t.h⟩) : Slot I J) =
    ((u.seed.i,⟨u.seed.g,u.seed.l,u.seed.r,u.h⟩) : Slot I J)
  rw [a,b]

def strip : Stripped (f.fst s.i) (f.snd s.i) α := b.choose _ s.mem s.active.delt

def params := (s.strip b).parameters s.active
def product := (s.strip b).a₁*(s.strip b).a₂
def external :=
  (f.fst s.i).s * delta (f.fst s.i) (f.snd s.i) *
    (s.strip b).b₁ * (s.strip b).b₂ * (s.strip b).d₁ * (s.strip b).d₂

def rotation (h : ℤ) := chooseResidue (s.product b) (s.params b).R h

def permitted (C : Finset ℕ) :=
  Tags.Accept (s.strip b).a₁.primeFactors (s.strip b).a₂.primeFactors (s.external b).primeFactors C

def paid :=
  Colour.fee (Tags.yes (s.strip b).a₁.primeFactors (s.strip b).a₂.primeFactors)
    (Tags.no (s.strip b).a₂.primeFactors (s.external b).primeFactors)

def shortWeight (β : ℕ → ℂ) := β (s.g*s.l) * star (β (s.g*s.r))

theorem productExternal : s.product b * s.external b = period (f.fst s.i) (f.snd s.i) := by
  rw [(s.strip b).total,Atom.q,(s.strip b).left]
  unfold product external Stripped.other Stripped.rightMain
  ring

theorem disjoint :
    Disjoint ((s.strip b).a₁.primeFactors ∪ (s.strip b).a₂.primeFactors)
      (s.external b).primeFactors := by
  apply factorDisjoint
  change Squarefree (s.product b * s.external b)
  rw [s.productExternal]
  exact (s.strip b).squarefree

theorem price :
    s.paid b = Colour.fee (s.strip b).a₁.primeFactors (s.strip b).a₂.primeFactors ^ 2 *
      Tags.outside (s.external b).primeFactors :=
  Tags.fee (s.disjoint b)

theorem ready :
    IsCoprime ((s.params b).Δ*((s.strip b).a₁:ℤ)*(s.params b).z)
      (((s.strip b).a₂:ℤ)*(s.params b).c) :=
  ((s.strip b).raw s.active (mem_Icc.mp s.lm).1 0).inner

end Seed

namespace Event
variable (t : Event f D N W) (b : Allocation f D α)

theorem rotation : (t.exterior b).j = t.seed.rotation b t.h := by
  rw [Seed.rotation,Seed.product,Nat.cast_mul]
  rfl

theorem plane : t.exterior b = corrected (t.seed.params b) (t.seed.rotation b t.h) := by
  rw [← t.rotation b]
  rfl

theorem slotQuotient :
    (t.row b).k = (t.h - t.seed.rotation b t.h * (t.seed.product b:ℤ)) /
      ((t.seed.params b).d₁ * (t.seed.params b).d₂) := by
  rw [← t.rotation b,Seed.product,Nat.cast_mul]
  rfl

theorem baseEq (M : ℝ) (β : ℕ → ℂ) (C : Finset ℕ) :
    baseColour b M β C t =
      if t.seed.permitted b C then
        t.seed.paid b * (f.factor t.seed.i * t.seed.shortWeight β) *
          ((M:ℂ)/t.seed.external b) / t.seed.product b
      else 0 := by
  unfold baseColour Colour.applyWeight bare
  change (if t.seed.permitted b C then
      t.seed.paid b * ((f.factor t.seed.i * t.seed.shortWeight β) *
        ((M:ℂ)/(period (f.fst t.seed.i) (f.snd t.seed.i):ℂ))) else 0) = _
  rw [← t.seed.productExternal b,Nat.cast_mul]
  split
  · simp only [div_eq_mul_inv,mul_inv]
    ring
  rfl

#print axioms Seed.seed_ext
#print axioms Seed.ready
#print axioms plane
#print axioms slotQuotient
#print axioms baseEq
end Event
end Gap287.G41.Double
