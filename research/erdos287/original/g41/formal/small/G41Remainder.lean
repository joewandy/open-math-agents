import G41Inside
import G41Explicit
import G41First
import G41ShortProduct

/-! An explicit pair of sufficient analytic statements. Only the part
beyond the proved complete-modulus ranges occurs in the hypotheses. -/
noncomputable section
namespace Gap287.G41.Short
open Finset Setup
open scoped Classical
set_option maxHeartbeats 3100000

def PrimeTail (a : Main.Data) (i j : ℕ) :=
  ∀ r ∈ Cells.signedRows, ∀ y ∈ Price.pieces r.bins, ∀ t : ℝ, t = 2.997 ∨ t = 2.999 →
    |right a 1 i j (supportSet a i j) (coefficient a i j) r y (x a.b a.M i t)| ≤
      Term.allowance a (x a.b a.M i t) / 2

def ProductTail (a : Main.Data) (i j : ℕ) :=
  ∀ y ∈ Switched.negativeSet, ∀ t : ℝ, t = 2.997 ∨ t = 2.999 →
    |tail a 1 i j (supportSet a i j) (coefficient a i j) y (x a.b a.M i t)| ≤
      Term.allowance a (x a.b a.M i t) / 2

def Remaining (M : ℕ) :=
  let a := PairReturn.sample M
  ∀ i ∈ a.test.labels, ∀ j ∈ a.test.labels, a.b.g i = a.b.g j → i ≠ j →
    PrimeTail a i j ∧ ProductTail a i j

private lemma halves {u w d : ℝ} (b : |u| ≤ d/2) (c : |w| ≤ d/2) : |u+w| ≤ d :=
  (abs_add_le ..).trans (by linarith only [b,c])

private lemma ends {t : ℝ} (h : t = 2.997 ∨ t = 2.999) : 1 ≤ t ∧ t ≤ 3 := by
  rcases h with rfl|rfl <;> norm_num

variable {M : ℕ} (big : Family.threshold (Family.exponent 4083 4079) ≤ M)
variable (bv : BV.Input)
include big bv

theorem combine (h : Remaining M) : Arithmetic.Target M := by
  let s := chosenSpec 1 (Or.inl rfl)
  let a := PairReturn.sample M
  intro i hi j hj hg ne
  obtain ⟨p,r⟩ := h i hi j hj hg ne
  have e := expansion s big hi hj ne
  refine ⟨supportSet a i j,coefficient a i j,e,?_,?_⟩
  · intro z hz y hy t ht
    obtain ⟨l,u⟩ := ends ht
    have pos := (sizes a.b big hi l u).1
    rw [separate]
    exact halves (paidPrime s big hi hj ne e bv pos (Marked.endHeight a.b big hi l u)
      (Term.plain _ (Length.logPower a.b big)) hz hy) (p z hz y hy t ht)
  intro y hy t ht
  obtain ⟨l,u⟩ := ends ht
  obtain ⟨pos,b,c⟩ := sizes a.b big hi l u
  have f : First a.b.k a.v := first a.b big bv
  have paid := product (Marked.baseHeight a.b big).vp f hy pos
  rw [separateProduct]
  exact halves (paidProduct s big hi hj ne e y pos b c paid) (r y hy t ht)

theorem located (me : Mertens.Input) (h : Remaining M) : Arithmetic.Located M :=
  Arithmetic.primes big bv me (combine big bv h)

theorem gap (me : Mertens.Input) (h : Remaining M) :
    (∃ z, 29970*M < 80001*z ∧ z+1 ≤ M ∧ G33.Omitted M z) ∧ G33.Safe M :=
  Arithmetic.gap big bv me (combine big bv h)

omit big in
theorem at8200 (me : Mertens.Input) (h : Remaining (Family.maximum 8200)) :
    Arithmetic.Located (Family.maximum 8200) ∧ G33.Safe (Family.maximum 8200) :=
  Arithmetic.at8200 bv me (combine ((Family.current 8200).mpr (by decide)) bv h)

#print axioms combine
#print axioms located
#print axioms gap
#print axioms at8200
end Gap287.G41.Short
