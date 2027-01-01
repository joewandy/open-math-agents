import G41DoubleTags
import G41DoubleTaperEvents

/-! All colour choices are made after fixing the ordered allocation and
the stripped intersection. No probability denominator involves a power of g. -/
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

theorem factorDisjoint {a b c : ℕ} (h : Squarefree ((a*b)*c)) :
    Disjoint (a.primeFactors ∪ b.primeFactors) c.primeFactors := by
  have m := Nat.coprime_of_squarefree_mul h
  have p : a*b ≠ 0 := by
    intro e
    rw [e,zero_mul] at h
    exact h.ne_zero rfl
  have l := Nat.primeFactors_mono (dvd_mul_right a b) p
  have r := Nat.primeFactors_mono (dvd_mul_left b a) p
  exact Disjoint.mono_left (union_subset l r) m.disjoint_primeFactors

namespace Event
variable (t : Event f D N W) (b : Allocation f D α)

def yes := Tags.yes (t.red b) (t.blue b)
def no := Tags.no (t.blue b) (t.external b).primeFactors

theorem clearTags : Disjoint (t.yes b) (t.no b) := by
  apply Tags.clear (t.disjoint b)
  apply factorDisjoint
  change Squarefree (t.product b * t.external b)
  rw [t.productExternal]
  exact (t.strip b).squarefree

theorem outsideBound (a : Layout w f D F H U P S R) :
    ‖Tags.outside (t.external b).primeFactors‖ ≤ P := by
  have h := (Nat.cast_le (α:=ℝ)).mpr
    (Erdos287.RoughMoebius.two_pow_primeFactors_card_le (t.externalPos b).ne')
  rw [Tags.outside,norm_pow,Complex.norm_ofNat]
  rw [Nat.cast_pow,Nat.cast_ofNat] at h
  exact h.trans (tau_of_dvd (periodPos _ _)
    (show t.external b ∣ period (f.fst t.i) (f.snd t.i) by
      rw [← t.productExternal b]
      exact dvd_mul_left _ _) (a.periods _ t.mem.1))

#print axioms clearTags
#print axioms outsideBound
end Event

def Grouping.fresh (z : Allocation f D α) (N : ℕ) (W : ℝ) : Finset ℕ :=
  univ.biUnion fun t : Event f D N W => t.yes z ∪ t.no z
end Gap287.G41.Double
