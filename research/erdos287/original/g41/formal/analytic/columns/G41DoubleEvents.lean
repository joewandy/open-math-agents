import G41DoublePrice

/-! Retain the original labels, including multiplicity, when supplying
the integer rows of the next square. No split depends on h or on either
short variable. -/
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

variable {W : ℝ} {α : ℤ}

abbrev Slot (I : Type u) (J : Type v) :=
  Index I J × (Σ _ : ℕ, ℕ × ℕ × ℤ)

namespace Family
variable (f : Family I J)

def slots (D N : ℕ) (W : ℝ) : Finset (Slot I J) :=
  f.indices ×ˢ (Icc 1 D).sigma fun g =>
    Icc 1 (N/g) ×ˢ Icc 1 (N/g) ×ˢ DIPoisson.finiteFrequencies ⌊W⌋₊

def admitted (D : ℕ) (t : Slot I J) :=
  Active D (f.fst t.1) (f.snd t.1) t.2.1 t.2.2.1 t.2.2.2.1

def retained (D N : ℕ) (W : ℝ) :=
  (f.slots D N W).filter fun t => f.admitted D t ∧ t.2.2.2.2 ≠ 0

def slotWeight (β : ℕ → ℂ) (t : Slot I J) : ℂ :=
  f.factor t.1 * (β (t.2.1*t.2.2.1) * star (β (t.2.1*t.2.2.2.1)))

def slotTerm (w : Window) (D : ℕ) (α : ℤ) (β : ℕ → ℂ) (t : Slot I J) : ℂ :=
  if a : f.admitted D t then
    f.slotWeight β t * peeledTerm a w α t.2.2.2.2
  else 0

theorem projectionSum (w : Window) (D N : ℕ) (W : ℝ) (α : ℤ) (β : ℕ → ℂ) :
    projectedSum w f D N W α β =
      ∑ t ∈ f.retained D N W, f.slotTerm w D α β t := by
  rw [projectedSum,collect,retained,sum_filter,slots,sum_product]
  apply sum_congr rfl
  intro i _
  rw [sum_sigma,peeledMoving,mul_sum]
  apply sum_congr rfl
  intro g _
  rw [sum_product,mul_sum]
  apply sum_congr rfl
  intro l _
  rw [sum_product,mul_sum]
  apply sum_congr rfl
  intro r _
  simp only [admitted,slotTerm,slotWeight,peeledSignal]
  by_cases a : Active D (f.fst i) (f.snd i) g l r
  · simp only [dite_eq_left a,mul_sum]
    apply sum_congr rfl
    intro h _
    by_cases z : h = 0
    · simp [z]
    simp only [z,ne_eq,not_false_eq_true,and_true,a,ite_true,ite_false]
    erw [dite_eq_left a]
    ring
  simp [a]

end Family

abbrev Event (f : Family I J) (D N : ℕ) (W : ℝ) := ↥(f.retained D N W)

structure Allocation (f : Family I J) (D : ℕ) (α : ℤ) where
  choose : ∀ i ∈ f.indices, delta (f.fst i) (f.snd i) ≤ D →
    Stripped (f.fst i) (f.snd i) α

namespace Event
variable (t : Event f D N W)

def i := t.val.1
def g := t.val.2.1
def l := t.val.2.2.1
def r := t.val.2.2.2.1
def h := t.val.2.2.2.2

theorem mem : t.i ∈ f.indices ∧ t.g ∈ Icc 1 D ∧
    t.l ∈ Icc 1 (N/t.g) ∧ t.r ∈ Icc 1 (N/t.g) ∧
    t.h ∈ DIPoisson.finiteFrequencies ⌊W⌋₊ := by
  have e := (mem_filter.mp t.property).1
  simp only [Family.slots,mem_product,mem_sigma] at e
  exact e

theorem active : Active D (f.fst t.i) (f.snd t.i) t.g t.l t.r :=
  (mem_filter.mp t.property).2.1

theorem hz : t.h ≠ 0 := (mem_filter.mp t.property).2.2

theorem lp : 0 < t.l := (mem_Icc.mp t.mem.2.2.1).1

theorem rp : 0 < t.r := (mem_Icc.mp t.mem.2.2.2.1).1

def amplitudeAt (w : Window) (β : ℕ → ℂ) :=
  f.slotWeight β t.val * physicalScale w (f.fst t.i) (f.snd t.i) t.h

variable (z : Allocation f D α)

def strip : Stripped (f.fst t.i) (f.snd t.i) α := z.choose _ t.mem.1 t.active.delt

def exterior := (t.strip z).base t.active t.h
def row := (t.strip z).line t.active t.h
def pivot := (t.strip z).pivot t.active t.h

def inner := Bridge.inner (t.exterior z) (t.row z) (t.exterior z).c (t.pivot z)

theorem supplies :
    Shared (t.exterior z) ∧ Legal (t.exterior z) (t.row z) ∧
      (t.exterior z).Δ*(t.row z).a₁*(t.exterior z).z*(t.pivot z) ≡ 1
        [ZMOD (t.row z).a₂*(t.exterior z).c] :=
  (t.strip z).supplied t.active t.lp _

theorem kept : Bridge.Retain (t.exterior z) (t.row z) :=
  ⟨(t.supplies z).2.1.frozen,(t.supplies z).2.1.split⟩

theorem exteriorBound :
    0 ≤ (t.exterior z).j ∧ (t.exterior z).j < (t.exterior z).R :=
  (t.strip z).indexBound t.active _

theorem term (w : Window) (β : ℕ → ℂ) :
    f.slotTerm w D α β t.val =
      wave (outside (t.exterior z)) * (t.amplitudeAt w β * wave (t.inner z)) := by
  rw [Family.slotTerm,dite_eq_left (show f.admitted D t.val from t.active)]
  change f.slotWeight β t.val * peeledTerm t.active w α t.h = _
  rw [(t.strip z).waveProduct t.active w t.lp]
  unfold amplitudeAt inner exterior row pivot
  ring
end Event

namespace Allocation
variable (z : Allocation f D α)

theorem sum (w : Window) (N : ℕ) (W : ℝ) (β : ℕ → ℂ) :
    projectedSum w f D N W α β =
      ∑ t : Event f D N W,
        wave (outside (t.exterior z)) * (t.amplitudeAt w β * wave (t.inner z)) := by
  rw [f.projectionSum,← sum_attach]
  change (∑ t ∈ (f.retained D N W).attach, _) =
    ∑ t ∈ (f.retained D N W).attach, _
  exact sum_congr rfl fun t _ => Event.term t z w β

#print axioms Event.supplies
#print axioms Event.kept
#print axioms sum
end Allocation
end Gap287.G41.Double
