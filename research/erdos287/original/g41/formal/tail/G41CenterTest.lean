import G41CenterKernel
import G41Tight

/-! Both complete-modulus discrepancies now ask for cancellation
against a fixed signed function of the original integer. -/
noncomputable section
namespace Gap287.G41.Center
open Setup Short Receipt Finset Real
open scoped Classical ArithmeticFunction
set_option maxHeartbeats 3100000

def primeTest (a : Main.Data) (i j : ℕ) : Prop :=
  ∀ r ∈ Cells.signedRows, ∀ y ∈ Price.pieces r.bins, ∀ t : ℝ, t = 2.997 ∨ t = 2.999 →
    let z := x a.b a.M i t
    |run (fun n => Λ n) z
      (directKernel a 1 i j (supportSet a i j) (coefficient a i j) r y z)| ≤ Term.allowance a z / 8

def productTest (a : Main.Data) (i j : ℕ) : Prop :=
  ∀ y ∈ Switched.negativeSet, ∀ t : ℝ, t = 2.997 ∨ t = 2.999 →
    let z := x a.b a.M i t
    |run (Term.count a.v y) z
      (listKernel a 1 i j (supportSet a i j) (coefficient a i j) z)| ≤ Term.allowance a z / 8

def need (M : ℕ) : Prop :=
  let a := PairReturn.sample M
  ∀ i ∈ a.test.labels, ∀ j ∈ a.test.labels, a.b.g i = a.b.g j → i ≠ j →
    primeTest a i j ∧ productTest a i j

theorem context {v i : ℕ} {a : Main.Data} (s : Genuine a.b v) (big : cut ≤ a.M)
    (hi : i ∈ a.test.labels) {t : ℝ} (ht : t = 2.997 ∨ t = 2.999) :
    Context a i (x a.b a.M i t) := by
  have t' : 1 ≤ t ∧ t ≤ 3 := by rcases ht with rfl|rfl <;> norm_num
  obtain ⟨p,lo,up⟩ := Large.height (a:=a) big hi t'.1 t'.2
  obtain ⟨fp,fs⟩ := Large.fixedBound s big hi
  exact ⟨Marked.baseHeight a.b big,p,lo,up,fp,fs,(s.reduced hi).1⟩

private lemma combine {u v h : ℝ} (pu : |u-v| ≤ h/8) (pv : |v| ≤ h/8) : |u| ≤ h/4 := by
  have e := abs_add_le (u-v) v
  rw [sub_add_cancel] at e
  linarith only [e,pu,pv]

theorem previous {M : ℕ} (big : cut ≤ M) (test : need M) : Large.needed M := by
  let s := chosenSpec 1 (Or.inl rfl)
  let a := PairReturn.sample M
  intro i hi j hj hg ne
  obtain ⟨p,l⟩ := test i hi j hj hg ne
  have e := expansion s big hi hj ne
  constructor
  · intro r hr y hy t ht
    exact combine (direct (context (a:=a) s big hi ht) hi e Loaded.source big
      (Term.plain _ (Length.logPower a.b big)) hr hy) (p r hr y hy t ht)
  intro y hy t ht
  exact combine (list (context (a:=a) s big hi ht) hi e
    (Short.first a.b big Loaded.source) hy) (l y hy t ht)

theorem original {M : ℕ} (big : cut ≤ M) (test : need M) : Short.Remaining M :=
  Large.original big (previous big test)

theorem gap {M : ℕ} (big : cut ≤ M) (test : need M) :
    (∃ z, 29970*M < 80001*z ∧ z+1 ≤ M ∧ G33.Omitted M z) ∧ G33.Safe M :=
  Large.gap big (previous big test)

theorem receipt (grid : ∀ M, Grid M → cut ≤ M → M < originalTop → need M) :
    OMA.R_Erdos287_erdos_287_R1_H2_R3_H3_R2_H2_R1.H2 ↔ Below cut :=
  Large.receipt fun M g l u => previous l (grid M g l u)


#print axioms context
#print axioms previous
#print axioms original
#print axioms gap
#print axioms receipt
end Gap287.G41.Center
