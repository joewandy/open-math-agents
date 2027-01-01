import G41Packed
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Recover the exact signed subset coefficient by Pascal's rule.
Rows here are lists of labelled bins with multiplicities. -/
namespace Gap287.G41.Reverse
set_option maxHeartbeats 3200000

def choices (x y : List ℕ) : ℕ := ∏ i ∈ y.toFinset, Nat.choose (x.count i) (y.count i)

def amount (x : List ℕ) (a : List ℕ × ℤ) : ℤ := a.2 * (choices x a.1 : ℤ)

def value (t : Book) (x : List ℕ) : ℤ := (t.map (amount x)).sum

def rawLoss (n : ℕ) : ℕ := n / Q - n % Q

private lemma zeroChoices {i : ℕ} {x y : List ℕ} (m : i ∈ y) (a : i ∉ x) : choices x y = 0 := by
  apply Finset.prod_eq_zero (List.mem_toFinset.mpr m)
  apply Nat.choose_eq_zero_of_lt
  rw [List.count_eq_zero_of_not_mem a]
  exact List.count_pos_iff.mpr m

private lemma invisible {i : ℕ} {y : List ℕ} (h : i ∉ y) (x : List ℕ) :
    choices (i::x) y = choices x y := by
  apply Finset.prod_congr rfl
  intro j hj
  have ne : i ≠ j := by
    rintro rfl
    exact h (List.mem_toFinset.mp hj)
  rw [List.count_cons_of_ne ne]

private def other (q : ℕ) (x y : List ℕ) : ℕ :=
  ∏ i ∈ y.toFinset.erase q, Nat.choose (x.count i) (y.count i)

private lemma distinguish (q : ℕ) (x y : List ℕ) :
    choices x y = Nat.choose (x.count q) (y.count q) * other q x y := by
  by_cases h : q ∈ y
  · exact (Finset.mul_prod_erase _ (fun i => Nat.choose (x.count i) (y.count i))
      (List.mem_toFinset.mpr h)).symm
  · have m : q ∉ y.toFinset := by simpa using h
    simp [other,choices,List.count_eq_zero_of_not_mem h,Finset.erase_eq_of_notMem m]

private lemma otherHead (q : ℕ) (x y : List ℕ) : other q x (q::y) = other q x y := by
  unfold other
  simp only [List.toFinset_cons,Finset.erase_insert_eq_erase]
  apply Finset.prod_congr rfl
  intro i hi
  rw [List.count_cons_of_ne (Finset.mem_erase.mp hi).1.symm]

private lemma otherSlot (q : ℕ) (x y : List ℕ) : other q (q::x) y = other q x y := by
  apply Finset.prod_congr rfl
  intro i hi
  rw [List.count_cons_of_ne (Finset.mem_erase.mp hi).1.symm]

theorem pascal (q : ℕ) (x y : List ℕ) :
    choices (q::x) (q::y) = choices x (q::y) + choices x y := by
  rw [distinguish q,distinguish q x (q::y),distinguish q x y,otherSlot,otherHead,
    List.count_cons_self,List.count_cons_self,Nat.choose_succ_succ]
  ring

private lemma preserve {t : Book} (a : legal t) {q : ℕ} (hi : 16 < q) (x : List ℕ) :
    value t (q::x) = value t x := by
  unfold value
  congr 1
  apply List.map_congr_left
  intro w hw
  have absent : q ∉ w.1 := fun h => (not_le.mpr hi) (orderBounds (a w hw).1 h).2
  unfold amount
  rw [invisible absent]

private lemma applyStep {t : Book} (a : legal t) {q : ℕ} (hq : 4 ≤ q)
    {x : List ℕ} (bound : ∀ i ∈ x, i ≤ q) : value t (q::x) = value (step q t) x := by
  induction t with
  | nil => rfl
  | cons w t ih =>
    have hl := (a w (.head _)).1
    have z := ih (fun y hy => a y (.tail _ hy))
    have cut (u : Book) (b : Book) : value (u++b) x = value u x + value b x := by
      simp [value]
    have add (w : List ℕ × ℤ) (u : Book) (l : List ℕ) :
        value (w::u) l = amount l w + value u l := rfl
    rw [step,cut] at z
    rw [add,z,step,cut]
    rcases lt_trichotomy (first w.1) q with h|h|h
    · have miss : q ∉ w.1 := by
        obtain ⟨xs,v⟩ := w
        cases xs with
        | nil => simp
        | cons i ys =>
          change i < q at h
          change ordered 16 (i::ys) = true at hl
          simp only [ordered,Bool.and_eq_true] at hl
          intro m
          rcases List.mem_cons.mp m with rfl|m
          · exact lt_irrefl _ h
          · exact (not_le.mpr h) (orderBounds hl.2 m).2
      have sm : trim q (w::t) = w::trim q t := List.filter_cons_of_pos (decide_eq_true h.le)
      have sd : derive q (w::t) = derive q t := by simp [derive,h.ne]
      rw [sm,sd,add]
      unfold amount
      rw [invisible miss]
      ring
    · obtain ⟨xs,v⟩ := w
      cases xs with
      | nil => simp [first] at h; omega
      | cons i ys =>
        change i = q at h
        subst i
        have sm : trim q ((q::ys,v)::t) = (q::ys,v)::trim q t := by simp [trim,first]
        have sd : derive q ((q::ys,v)::t) = (ys,v)::derive q t := by simp [derive,first]
        rw [sm,sd,add,add]
        simp only [amount,pascal,Nat.cast_add]
        ring
    · have m : first w.1 ∈ w.1 := by
        cases e : w.1 with
        | nil => rw [e,first] at h; omega
        | cons => exact .head _
      have absent : first w.1 ∉ q::x := by
        intro k
        rcases List.mem_cons.mp k with e|k
        · omega
        · exact (not_le.mpr h) (bound _ k)
      have sm : trim q (w::t) = trim q t := by simp [trim,not_le.mpr h]
      have sd : derive q (w::t) = derive q t := by simp [derive,h.ne']
      rw [sm,sd]
      simp [amount,zeroChoices m absent]

def updated (q : ℕ) (t : Book) : Book := if q ≤ 16 then step q t else t

theorem stepValue {t : Book} (a : legal t) {q : ℕ} (hq : 4 ≤ q)
    {x : List ℕ} (bound : ∀ i ∈ x, i ≤ q) :
    value (updated q t) x = value t (q::x) := by
  unfold updated
  split
  · exact (applyStep a hq bound).symm
  · exact (preserve a (by omega) x).symm

theorem stepWord {q : ℕ} (hq : 4 ≤ q) {t : Book} (a : legal t) (b : mass t < Q) :
    advance (word t) q = word (updated q t) := by
  unfold updated
  split
  · rename_i h
    exact advanceExact hq h a b
  · rename_i h
    funext k
    simp [advance,h]

private lemma splitZero (t : Book) :
    ∃ p n : ℕ, word t 0 = p+n*Q ∧ value t [] = (p:ℤ)-n ∧ p ≤ mass t := by
  induction t with
  | nil => exact ⟨0,0,by simp [word],by simp [value],le_rfl⟩
  | cons w t ih =>
    obtain ⟨p,n,h,hv,hm⟩ := ih
    obtain ⟨xs,v⟩ := w
    have z : value ((xs,v)::t) [] = v * (choices [] xs : ℤ) + value t [] := rfl
    rw [z,show word ((xs,v)::t) 0 = token (xs,v) 0 + word t 0 by rfl,h,hv]
    change ∃ p' n' : ℕ, _ ∧ _ ∧ p' ≤ v.natAbs + mass t
    cases xs with
    | nil =>
      refine ⟨v.toNat+p,(-v).toNat+n,?_,?_,?_⟩
      · simp [token,rank,encode]
        ring
      · simp [choices]
        omega
      · omega
    | cons i l =>
      refine ⟨p,n,?_,?_,by omega⟩
      · simp [token]
      · simp [zeroChoices (i := i) (.head _) (by simp : i ∉ ([] : List ℕ))]

theorem lossExact {t : Book} (h : mass t < Q) :
    rawLoss (word t 0) = (-value t []).toNat := by
  obtain ⟨p,n,a,b,c⟩ := splitZero t
  have d := c.trans_lt h
  rw [rawLoss,a,b,Nat.add_mul_div_right _ _ (by decide : 0 < Q),Nat.div_eq_of_lt d,
    Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt d]
  omega

#print axioms pascal
#print axioms stepValue
#print axioms stepWord
#print axioms lossExact
end Gap287.G41.Reverse
