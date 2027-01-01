import G41DirectMain
import G41ReverseMain
import G41RosserNormalize
import G41Mertens
import G41PrimeReturn

/-! Return from two specific discrepancy problems to the genuine lists.
The progression can be chosen before either estimate. -/
noncomputable section
namespace Gap287.G41.PairReturn
open Finset Setup
set_option maxHeartbeats 2600000

def prices : Test.Prices := ⟨3.273362,0.035254,3.1,0.0000005,0.0000005,
  le_rfl,le_rfl,le_rfl,by norm_num⟩

variable {a : Main.Data} {v i j M : ℕ} {b : Forms}

structure Transfers (a : Main.Data) (v : ℕ) : Prop where
  direct : ∀ i ∈ a.test.labels, ∀ j ∈ a.test.labels, a.b.g i = a.b.g j → i ≠ j →
    DirectMain.Discrepancy a v i j
  reverse : ∀ i ∈ a.test.labels, ∀ j ∈ a.test.labels, a.b.g i = a.b.g j → i ≠ j →
    ReverseMain.Discrepancy a v i j

def Reserve (a : Main.Data) (v : ℕ) := ∀ i ∈ a.test.labels, ∀ j ∈ a.test.labels,
  a.b.g i = a.b.g j → i ≠ j → DirectReturn.Reserve a v i j

theorem unreserved (a : Main.Data) : Reserve a 1 :=
  fun i _ j _ _ _ => DirectReturn.plain a i j

variable (bv : BV.Input) (me : Mertens.Input) (s : Genuine b v)
variable (big : Family.threshold (Family.exponent 4083 4079) ≤ M)
include me big

theorem product : Partner.Product (Progression.data M s) v (Real.exp Real.eulerMascheroniConstant) :=
  ⟨(Mertens.actual me s big (le_rfl : (1:ℝ)/34 ≤ 1/34) (by norm_num)).1,
    fun _ l u => (Mertens.actual me s big l u).2.1,
    fun _ l u => (Mertens.actual me s big l u).2.2⟩

include bv

theorem pairs (h : Transfers (Progression.data M s) v)
    (r : Reserve (Progression.data M s) v) :
    Main.Pair (Progression.data M s) prices := by
  intro i hi j hj g ne
  have z := Partner.budget (Univariate.data s big) hi hj ne Rosser.normalized (product me s big)
  exact ⟨DirectMain.settled bv s big hj z (r i hi j hj g ne) (h.direct i hi j hj g ne),
    ReverseMain.settled bv s big hi hj z (h.reverse i hi j hj g ne)⟩

theorem inputs (h : Transfers (Progression.data M s) v)
    (r : Reserve (Progression.data M s) v) :
    let a := Progression.data M s
    b.Inputs M a.test.P (Moment.long a.test) a.test.w (Moment.rate a.test a.d) :=
  Main.moments big (Progression.harmonics s big) (PrimeReturn.single bv s big)
    (pairs bv me s big h r)

theorem gap (h : Transfers (Progression.data M s) v)
    (r : Reserve (Progression.data M s) v) :
    (∃ z, 29970*M < 80001*z ∧ z+1 ≤ M ∧ G33.Omitted M z) ∧ G33.Safe M :=
  Forms.allStarts big (inputs bv me s big h r)

/-- No reserved prime is needed for this sufficient condition. The
two residual estimates must then hold on the same unreserved class. -/
def sample (M : ℕ) := Progression.data M (chosenSpec 1 (Or.inl rfl))
def Required (M : ℕ) := Transfers (sample M) 1

theorem plain (h : Required M) :
    (∃ z, 29970*M < 80001*z ∧ z+1 ≤ M ∧ G33.Omitted M z) ∧ G33.Safe M :=
  gap bv me (chosenSpec 1 (Or.inl rfl)) big h (unreserved _)

omit big in
theorem at8200 (h : Required (Family.maximum 8200)) :
    G33.Safe (Family.maximum 8200) :=
  (plain bv me ((Family.current 8200).mpr (by decide)) h).2

#print axioms unreserved
#print axioms product
#print axioms pairs
#print axioms inputs
#print axioms gap
#print axioms plain
#print axioms at8200
end Gap287.G41.PairReturn
