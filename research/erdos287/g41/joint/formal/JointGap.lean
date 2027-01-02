import JointWitness
import PairProduct
import DirectGap

/-! G41b for the restricted score on the original G41 forms. -/
noncomputable section
namespace Gap287.G41.Direct.Joint
open Finset Moment Credit Signed
set_option maxHeartbeats 3000000

variable {x : Main.Data} {A : ℕ → ℝ}

/-- One remaining lower bound, with each group clipped before summing. -/
def Six (x : Main.Data) (A : ℕ → ℝ) :=
  8.00526 * weight x.test ≤ least x.test (perGroup x.test (Pair.F23 x.v A) 6)

/-- Alternative lower bound, with the triple total clipped after summing. -/
def EightHalf (x : Main.Data) (A : ℕ → ℝ) :=
  8.46534 * weight x.test ≤ least x.test (perTriple x.test (Pair.F23 x.v A) 8.5)

theorem consequences (prime : ∀ t : ℕ, t.Prime → A t = 1)
    (e : Estimates x.test A (Moment.rate x.test x.d)) (bad : ¬ Separated x.test) :
    Witness x.test (Pair.F23 x.v A) ∧ ¬ Six x A ∧ ¬ EightHalf x A := by
  have w := Pair.test x.v A prime
  obtain ⟨six, eight⟩ := necessary w e bad
  exact ⟨witness w e bad, six.not_ge, eight.not_ge⟩

theorem separate (prime : ∀ t : ℕ, t.Prime → A t = 1)
    (e : Estimates x.test A (Moment.rate x.test x.d))
    (h : Six x A ∨ EightHalf x A) : Separated x.test := by
  have w := Pair.test x.v A prime
  exact h.elim (separate6 w e) (separate85 w e)

theorem gap (big : Receipt.cut ≤ x.M) (prime : ∀ t : ℕ, t.Prime → A t = 1)
    (e : Estimates x.test A (Moment.rate x.test x.d)) (h : Six x A ∨ EightHalf x A) :
    (∃ z, 29970*x.M < 80001*z ∧ z+1 ≤ x.M ∧ G33.Omitted x.M z) ∧ G33.Safe x.M :=
  from_separation big (separate prime e h)

#print axioms consequences
#print axioms separate
#print axioms gap
end Gap287.G41.Direct.Joint
