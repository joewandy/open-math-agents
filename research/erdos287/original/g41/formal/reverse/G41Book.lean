import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A book of residual signed rows. Adding a labelled occurrence copies
a row if it begins with that bin and removes exactly one mark from the copy. -/
namespace Gap287.G41.Reverse
set_option maxHeartbeats 2000000

abbrev Book := List (List ℕ × ℤ)
abbrev Q : ℕ := 18446744073709551616
abbrev B : ℕ := 340282366920938463463374607431768211456

def ordered : ℕ → List ℕ → Bool
  | _, [] => true
  | m, q::l => decide (4 ≤ q ∧ q ≤ m) && ordered q l

def legal (t : Book) : Prop :=
  ∀ w ∈ t, ordered 16 w.1 = true ∧ w.1.length ≤ 5

theorem orderMono {l : List ℕ} {n m : ℕ} (a : ordered n l = true) (h : n ≤ m) :
    ordered m l = true := by
  cases l with
  | nil => rfl
  | cons q l =>
    simp only [ordered,Bool.and_eq_true,decide_eq_true_eq] at a ⊢
    exact ⟨⟨a.1.1,a.1.2.trans h⟩,a.2⟩

theorem orderBounds {l : List ℕ} {m : ℕ} (a : ordered m l = true) {q : ℕ}
    (h : q ∈ l) : 4 ≤ q ∧ q ≤ m := by
  induction l generalizing m with
  | nil => simp at h
  | cons i l ih =>
    simp only [ordered,Bool.and_eq_true,decide_eq_true_eq] at a
    rcases List.mem_cons.mp h with rfl|h
    · exact a.1
    · exact ih (orderMono a.2 a.1.2) h

def first : List ℕ → ℕ
  | [] => 0
  | x::_ => x

def trim (q : ℕ) (t : Book) : Book := t.filter fun w => decide (first w.1 ≤ q)

def derive (q : ℕ) (t : Book) : Book :=
  (t.filter fun w => decide (first w.1 = q)).map fun w => (w.1.tail,w.2)

def step (q : ℕ) (t : Book) := trim q t ++ derive q t

theorem legalTrim {q : ℕ} {t : Book} (h : legal t) : legal (trim q t) :=
  fun w hw => h w (List.mem_filter.mp hw).1

theorem legalStep {q : ℕ} {t : Book} (h : legal t) : legal (step q t) := by
  intro w hw
  rcases List.mem_append.mp hw with a|a
  · exact legalTrim h w a
  · obtain ⟨⟨xs,c⟩,u,rfl⟩ := List.mem_map.mp a
    obtain ⟨e,k⟩ := h _ (List.mem_filter.mp u).1
    cases xs with
    | nil => exact ⟨rfl,by simp⟩
    | cons i l =>
      change ordered 16 (i::l) = true at e
      change (i::l).length ≤ 5 at k
      simp only [ordered,Bool.and_eq_true,decide_eq_true_eq] at e
      exact ⟨orderMono e.2 e.1.2,(Nat.le_succ _).trans k⟩

def mass (t : Book) : ℕ := (t.map fun w => w.2.natAbs).sum

private lemma massFilter (p : List ℕ × ℤ → Bool) (t : Book) :
    mass (t.filter p) ≤ mass t := by
  induction t with
  | nil => exact le_rfl
  | cons w t ih =>
    by_cases b : p w = true
    · rw [List.filter_cons_of_pos b]
      exact Nat.add_le_add_left ih _
    · rw [List.filter_cons_of_neg b]
      exact ih.trans (Nat.le_add_left _ _)

theorem massTrim (q : ℕ) (t : Book) : mass (trim q t) ≤ mass t := massFilter _ _

theorem massStep (q : ℕ) (t : Book) : mass (step q t) ≤ 2*mass t := by
  have d : mass (derive q t) ≤ mass t := by
    simp only [derive,mass,List.map_map]
    exact massFilter _ _
  rw [step,mass,List.map_append,List.sum_append]
  change mass (trim q t) + mass (derive q t) ≤ _
  have z := massTrim q t
  omega

/-- Rank within the layer of words of fixed length, in colex order.
The first bin is the largest. -/
def rank : List ℕ → ℕ
  | [] => 0
  | q::l => Nat.choose (q-4+l.length) (l.length+1) + rank l

def span (q k : ℕ) : ℕ := Nat.choose (q-4+k) k
def offset (q k : ℕ) : ℕ := Nat.choose (q-4+k) (k+1)

theorem spanSucc (q k : ℕ) : span q (k+1) = offset q k + span q k := by
  unfold span offset
  rw [← Nat.add_assoc,Nat.choose_succ_succ,add_comm]

private lemma gap {q k v : ℕ} (h : 4 ≤ q) (l : q < v) :
    span q (k+1) ≤ offset v k := by
  apply Nat.choose_le_choose
  omega

theorem rankUpper {xs : List ℕ} {m : ℕ} (h : ordered m xs = true) :
    rank xs < span m xs.length := by
  induction xs generalizing m with
  | nil => simp [rank,span]
  | cons q l ih =>
    simp only [ordered,Bool.and_eq_true,decide_eq_true_eq] at h
    have u := ih h.2
    have v : span q (l.length+1) ≤ span m (l.length+1) := by
      apply Nat.choose_le_choose
      omega
    apply lt_of_lt_of_le _ v
    rw [spanSucc,rank]
    exact Nat.add_lt_add_left u _

theorem rankBelow {xs : List ℕ} (h : ordered 16 xs = true) {q : ℕ}
    (le : first xs ≤ q) : rank xs < span q xs.length := by
  apply rankUpper
  cases xs with
  | nil => rfl
  | cons i l =>
    simp only [ordered,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
    exact ⟨⟨h.1.1,le⟩,h.2⟩

theorem rankAbove {xs : List ℕ} {q : ℕ} (hq : 4 ≤ q)
    (lt : q < first xs) : span q xs.length ≤ rank xs := by
  cases xs with
  | nil => simp [first] at lt
  | cons i l => exact (gap (k := l.length) hq lt).trans (Nat.le_add_right _ _)

theorem rankPrev {xs : List ℕ} {q k : ℕ} (h : ordered 16 xs = true)
    (lt : first xs < q) (len : xs.length = k+1) : rank xs < offset q k := by
  cases xs with
  | nil => simp at len
  | cons i l =>
    have hi := (orderBounds h (.head _)).1
    have a := rankBelow (q := i) h le_rfl
    rw [len] at a
    exact a.trans_le (gap hi lt)

#print axioms orderMono
#print axioms orderBounds
#print axioms legalTrim
#print axioms legalStep
#print axioms massTrim
#print axioms massStep
#print axioms spanSucc
#print axioms rankUpper
#print axioms rankBelow
#print axioms rankAbove
#print axioms rankPrev
end Gap287.G41.Reverse
