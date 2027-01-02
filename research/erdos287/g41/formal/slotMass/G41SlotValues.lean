import G41RefSlots

/-! Prices of the independent products, including both dummy and mixed
slots. Labels are paired in the original order before taking the product. -/
noncomputable section
namespace Gap287.G41.Slots
open Finset Univariate
open scoped Classical
set_option maxHeartbeats 2400000

variable {k i j : ℕ} {E : Finset ℕ} {l r : Option ℕ} {a : Main.Data}

/-- Combine the two Boolean slots at each label. The dummy right slot
has mass one, so an unmarked label pays just its left factor. -/
private def block (f : Kind → ℝ) (E : Finset ℕ) (l r : Option ℕ) (i : ℕ) : ℝ :=
  if i ∈ E then
    (if l = some i then f .long else f .marked) * (if r = some i then f .long else f .marked)
  else if l = some i then (if r = some i then f .long else f .mixed)
  else if r = some i then f .mixed else f .ordinary

private def blocks (k : ℕ) (f : Kind → ℝ) (E : Finset ℕ) (l r : Option ℕ) :=
  ∏ i ∈ range k, block f E l r i

private lemma pairSlots (k : ℕ) (f : Kind → ℝ) (u : f .unit = 1)
    (E : Finset ℕ) (l r : Option ℕ) :
    (∏ t : Idx k, f (label E l r t)) = blocks k f E l r := by
  rw [Fintype.prod_prod_type,blocks,← Fin.prod_univ_eq_prod_range]
  apply prod_congr rfl
  intro t _
  rw [Fintype.prod_bool]
  by_cases e : t.val ∈ E <;> by_cases a : l = some t.val <;> by_cases b : r = some t.val <;>
    simp [label,block,e,a,b,u,mul_comm]

private lemma baseEq (a : Main.Data) (E : Finset ℕ) (l r : Option ℕ) :
    base a E l r = blocks a.b.k (trueMass a) E l r := by
  simp only [base,Truncation.total,Truncation.mass,small,w,truePrice]
  exact pairSlots _ _ rfl _ _ _

private lemma topEq (a : Main.Data) (E : Finset ℕ) (l r : Option ℕ) :
    top a E l r = blocks a.b.k (upperMass a) E l r := by
  simp only [top,Truncation.total,Truncation.mass,large,w,topPrice]
  exact pairSlots _ _ rfl _ _ _

private lemma swap (f : Kind → ℝ) :
    blocks k f E l r = blocks k f E r l := by
  apply prod_congr rfl
  intro t _
  by_cases e : t ∈ E <;> by_cases a : l = some t <;> by_cases b : r = some t <;>
    simp [block,e,a,b,mul_comm]

theorem symmetry (a : Main.Data) (E : Finset ℕ) (l r : Option ℕ) :
    base a E l r = base a E r l ∧ top a E l r = top a E r l := by
  rw [baseEq,baseEq,topEq,topEq]
  exact ⟨swap _,swap _⟩

private lemma oneSpecial {F : ℕ → ℝ} {c : ℝ} (hi : i ∈ range k)
    (h : ∀ n, i ≠ n → F n = c) :
    (∏ n ∈ range k, F n) = c^(k-1)*F i := by
  have e : (∏ n ∈ (range k).erase i, F n) = ∏ _n ∈ (range k).erase i, c := by
    apply prod_congr rfl
    exact fun n hn => h n (mem_erase.mp hn).1.symm
  rw [← prod_erase_mul _ _ hi,e,prod_const,card_erase_of_mem hi,card_range]

private lemma twoSpecial {F : ℕ → ℝ} {c : ℝ} (hi : i ∈ range k) (hj : j ∈ range k)
    (n : i ≠ j) (h : ∀ t, i ≠ t → j ≠ t → F t = c) :
    (∏ t ∈ range k, F t) = c^(k-2)*F j*F i := by
  have j' : j ∈ (range k).erase i := mem_erase.mpr ⟨n.symm,hj⟩
  have e : (∏ t ∈ ((range k).erase i).erase j, F t) =
      ∏ _t ∈ ((range k).erase i).erase j, c := by
    apply prod_congr rfl
    intro t ht
    obtain ⟨tj,li⟩ := mem_erase.mp ht
    exact h t (mem_erase.mp li).1.symm tj.symm
  rw [← prod_erase_mul _ _ hi,← prod_erase_mul _ _ j',e,prod_const,card_erase_of_mem j',
    card_erase_of_mem hi,card_range,Nat.sub_sub]

private lemma shortProduct (f : Kind → ℝ) (sub : E ⊆ range k) :
    blocks k f E none none = f .ordinary ^ (k-E.card) * f .marked ^ (2*E.card) := by
  have mark : (∏ i ∈ E, block f E none none i) = ∏ _i ∈ E, (f .marked)^2 := by
    apply prod_congr rfl
    intro i hi
    simp [block,hi,sq]
  have reg : (∏ i ∈ range k \ E, block f E none none i) =
      ∏ _i ∈ range k \ E, f .ordinary := by
    apply prod_congr rfl
    intro i hi
    simp [block,(mem_sdiff.mp hi).2]
  rw [blocks,← prod_sdiff sub,reg,mark,prod_const,prod_const,card_sdiff_of_subset sub,
    card_range,pow_mul]

private lemma crossProduct (f : Kind → ℝ) (hi : i ∈ range k) :
    blocks k f ∅ none (some i) = f .ordinary ^ (k-1) * f .mixed := by
  rw [blocks,oneSpecial (c := f .ordinary) hi]
  · simp [block]
  · intro t n
    simp [block,n]

private lemma equalProduct (f : Kind → ℝ) (hi : i ∈ range k) :
    blocks k f ∅ (some i) (some i) = f .ordinary ^ (k-1) * f .long := by
  rw [blocks,oneSpecial (c := f .ordinary) hi]
  · simp [block]
  · intro t n
    simp [block,n]

private lemma unequalProduct (f : Kind → ℝ) (hi : i ∈ range k) (hj : j ∈ range k)
    (n : i ≠ j) :
    blocks k f ∅ (some i) (some j) = f .ordinary ^ (k-2) * f .mixed ^ 2 := by
  rw [blocks,twoSpecial (c := f .ordinary) hi hj n]
  · simp [block,n,n.symm,sq,mul_assoc]
  · intro t it jt
    simp [block,it,jt]

private lemma ownProduct (f : Kind → ℝ) (hi : i ∈ range k) :
    blocks k f {i} none (some i) = f .ordinary ^ (k-1) * f .marked * f .long := by
  rw [blocks,oneSpecial (c := f .ordinary) hi]
  · simp [block,mul_assoc]
  · intro t n
    simp [block,n,n.symm]

private lemma otherProduct (f : Kind → ℝ) (hi : i ∈ range k) (hj : j ∈ range k)
    (n : i ≠ j) :
    blocks k f {j} none (some i) =
      f .ordinary ^ (k-2) * (f .marked)^2 * f .mixed := by
  rw [blocks,twoSpecial (c := f .ordinary) hi hj n]
  · simp [block,n,sq]
  · intro t it jt
    simp [block,it,jt.symm]

/-- Two short polynomials, with any marked set supported on the labels. -/
theorem pp (a : Main.Data) (sub : E ⊆ a.test.labels) :
    base a E none none = a.I^(a.b.k-E.card) * a.J^(2*E.card) ∧
    top a E none none = a.I^(a.b.k-E.card) * a.J^(2*E.card) := by
  change E ⊆ range a.b.k at sub
  rw [baseEq,topEq,shortProduct _ sub,shortProduct _ sub]
  exact ⟨rfl,rfl⟩

theorem ppEmpty (a : Main.Data) :
    base a ∅ none none = a.I^a.b.k ∧ top a ∅ none none = a.I^a.b.k := by
  simpa using pp a (empty_subset _)

theorem ppSingle (hi : i ∈ a.test.labels) :
    base a {i} none none = a.I^(a.b.k-1)*a.J^2 ∧
    top a {i} none none = a.I^(a.b.k-1)*a.J^2 := by
  simpa using pp a (singleton_subset_iff.mpr hi)

theorem ppTwo (a : Main.Data) (sub : E ⊆ a.test.labels) (two : E.card = 2) :
    base a E none none = a.I^(a.b.k-2)*a.J^4 ∧
    top a E none none = a.I^(a.b.k-2)*a.J^4 := by
  have h := pp a sub
  rw [two] at h
  exact h

theorem ppPair (hi : i ∈ a.test.labels) (hj : j ∈ a.test.labels) (ne : i ≠ j) :
    base a {i,j} none none = a.I^(a.b.k-2)*a.J^4 ∧
    top a {i,j} none none = a.I^(a.b.k-2)*a.J^4 := by
  refine ppTwo a ?_ ?_
  · exact insert_subset hi (singleton_subset_iff.mpr hj)
  · simp [ne]

/-- With no mark, a single long slot cannot match a short one. -/
theorem pq (hi : i ∈ a.test.labels) :
    base a ∅ none (some i) = 0 ∧ top a ∅ none (some i) = a.I^(a.b.k-1)*a.J := by
  change i ∈ range a.b.k at hi
  rw [baseEq,topEq,crossProduct _ hi,crossProduct _ hi]
  exact ⟨mul_zero _,rfl⟩

theorem qq (hi : i ∈ a.test.labels) (hj : j ∈ a.test.labels) :
    base a ∅ (some i) (some j) =
      (if i = j then a.I^(a.b.k-1)*keptLong a else 0) ∧
    top a ∅ (some i) (some j) =
      (if i = j then a.I^(a.b.k-1)*totalLong a else a.I^(a.b.k-2)*a.J^2) := by
  change i ∈ range a.b.k at hi
  change j ∈ range a.b.k at hj
  rw [baseEq,topEq]
  by_cases e : i = j
  · subst j
    rw [equalProduct _ hi,equalProduct _ hi,if_pos rfl,if_pos rfl]
    exact ⟨rfl,rfl⟩
  · rw [unequalProduct _ hi hj e,unequalProduct _ hi hj e,if_neg e,if_neg e]
    exact ⟨by simp [trueMass],rfl⟩

/-- At the marked prime j, only a long term in position j survives.
The enlarged support still pays for the two independent marked shorts
and a third mixed slot when i and j differ. -/
theorem pqMarked (hi : i ∈ a.test.labels) (hj : j ∈ a.test.labels) :
    base a {j} none (some i) =
      (if i = j then a.I^(a.b.k-1)*a.J*keptLong a else 0) ∧
    top a {j} none (some i) =
      (if i = j then a.I^(a.b.k-1)*a.J*totalLong a else a.I^(a.b.k-2)*a.J^3) := by
  change i ∈ range a.b.k at hi
  change j ∈ range a.b.k at hj
  rw [baseEq,topEq]
  by_cases e : i = j
  · subst j
    rw [ownProduct _ hi,ownProduct _ hi,if_pos rfl,if_pos rfl]
    exact ⟨rfl,rfl⟩
  · rw [otherProduct _ hi hj e,otherProduct _ hi hj e,if_neg e,if_neg e]
    refine ⟨mul_zero _,?_⟩
    simp only [upperMass]
    ring

#print axioms symmetry
#print axioms pp
#print axioms ppEmpty
#print axioms ppSingle
#print axioms ppTwo
#print axioms ppPair
#print axioms pq
#print axioms qq
#print axioms pqMarked
end Gap287.G41.Slots
