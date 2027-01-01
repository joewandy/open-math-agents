import G41WindowReturn
import G41CenterTest

/-! The same sufficient condition for the original pair and for H2.
The narrow windows carry the original signs and complete moduli. -/
noncomputable section
namespace Gap287.G41.Boxes
open Setup Short Receipt Finset Real
open scoped Classical ArithmeticFunction
set_option maxHeartbeats 3200000

def smoothTest (a : Main.Data) (i j : ℕ) : Prop :=
  ∀ r ∈ Cells.signedRows, ∀ y ∈ Price.pieces r.bins, ∀ t : ℝ, t = 2.997 ∨ t = 2.999 →
    let z := x a.b a.M i t
    prime z (Center.directKernel a 1 i j (supportSet a i j) (coefficient a i j) r y z)

def reversedTest (a : Main.Data) (i j : ℕ) : Prop :=
  ∀ y ∈ Switched.negativeSet, ∀ t : ℝ, t = 2.997 ∨ t = 2.999 →
    let z := x a.b a.M i t
    ordered a.v z y (Center.listKernel a 1 i j (supportSet a i j) (coefficient a i j) z)

def required (M : ℕ) : Prop :=
  let a := PairReturn.sample M
  ∀ i ∈ a.test.labels, ∀ j ∈ a.test.labels, a.b.g i = a.b.g j → i ≠ j →
    smoothTest a i j ∧ reversedTest a i j

theorem centered {M : ℕ} (big : cut ≤ M) (test : required M) : Center.need M := by
  let s := chosenSpec 1 (Or.inl rfl)
  let a := PairReturn.sample M
  intro i hi j hj hg ne
  obtain ⟨p,l⟩ := test i hi j hj hg ne
  have e := expansion s big hi hj ne
  constructor
  · intro r hr y hy t ht
    have u := Center.context (a:=a) s big hi ht
    apply primeBound u.height.vp u.last u.pos _ (p r hr y hy t ht)
    intro b hb
    exact Thin.prime u s hi hj ne e hb big
      (Term.plain _ (Length.logPower a.b big)) hr hy
  intro y hy t ht
  have u := Center.context (a:=a) s big hi ht
  apply orderedBound u.height.vp u.last u.pos _ hy (l y hy t ht)
  intro b hb
  exact Thin.list u s hi hj ne e hb

theorem original {M : ℕ} (big : cut ≤ M) (test : required M) : Short.Remaining M :=
  Center.original big (centered big test)

theorem gap {M : ℕ} (big : cut ≤ M) (test : required M) :
    (∃ z, 29970*M < 80001*z ∧ z+1 ≤ M ∧ G33.Omitted M z) ∧ G33.Safe M :=
  Reduction.gap big (original big test)

theorem receipt (grid : ∀ M, Grid M → cut ≤ M → M < originalTop → required M) :
    OMA.R_Erdos287_erdos_287_R1_H2_R3_H3_R2_H2_R1.H2 ↔ Below cut :=
  H2.receipt fun M g l u => original l (grid M g l u)

theorem at8200 (test : required (Family.maximum 8200)) :
    Arithmetic.Located (Family.maximum 8200) ∧ G33.Safe (Family.maximum 8200) ∧
      Strip29.Clear (Family.maximum 8200) := by
  have u := original ((Family.current 8200).mpr (by decide)) test
  exact ⟨(Reduction.at8200 u).1,(Reduction.at8200 u).2,H2.at8200 u⟩

#print axioms centered
#print axioms original
#print axioms gap
#print axioms receipt
#print axioms at8200
end Gap287.G41.Boxes
