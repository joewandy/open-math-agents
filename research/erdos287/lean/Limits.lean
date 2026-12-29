import Mathlib

/-! A limitation on linear programs built only from the two types of clauses.
The variables for undecided denominators may all be set to one half. -/

namespace Gap287.G23a.Linear
open Finset

/-- Each set in hit must contain a chosen site. Each set in miss must
contain an omitted site. Membership variables are relaxed to fractions. -/
def Relaxed (hit miss : Finset (Finset ℕ)) (x : ℕ → ℚ) : Prop :=
  (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
  (∀ C ∈ hit, 1 ≤ ∑ i ∈ C, x i) ∧
  (∀ C ∈ miss, 1 ≤ ∑ i ∈ C, (1 - x i))

/-- A clause is already satisfied, or still has at least two available choices. -/
def OpenOrMet (yes no : Set ℕ) (C : Finset ℕ) : Prop :=
  (∃ i ∈ C, i ∈ yes) ∨ ∃ i ∈ C, ∃ j ∈ C, i ≠ j ∧ i ∉ no ∧ j ∉ no

/-- No clause still forces a new decision under this partial assignment. -/
def Stable (hit miss : Finset (Finset ℕ)) (yes no : Set ℕ) : Prop :=
  Disjoint yes no ∧ (∀ C ∈ hit, OpenOrMet yes no C) ∧
                     (∀ C ∈ miss, OpenOrMet no yes C)

theorem support {C : Finset ℕ} {f : ℕ → ℚ} {yes no : Set ℕ}
    (le : ∀ i, f i ≤ 1) (one : ∀ i, f i = 1 → i ∈ yes)
    (zero : ∀ i, i ∈ no → f i = 0) (ok : 1 ≤ ∑ i ∈ C, f i) : OpenOrMet yes no C := by
  have ex : ∃ i ∈ C, f i ≠ 0 := by
    by_contra! bad
    rw [sum_eq_zero bad] at ok
    norm_num at ok
  obtain ⟨i,hi,fi⟩ := ex
  by_cases other : ∃ j ∈ C, j ≠ i ∧ f j ≠ 0
  · obtain ⟨j,hj,ne,fj⟩ := other
    exact .inr ⟨i,hi,j,hj,ne.symm,fun h => fi (zero i h),fun h => fj (zero j h)⟩
  push Not at other
  rw [sum_eq_single_of_mem i hi other] at ok
  exact .inl ⟨i,hi,one i (le_antisymm (le i) ok)⟩

theorem fill {C : Finset ℕ} {f : ℕ → ℚ} {yes no : Set ℕ}
    (nn : ∀ i, 0 ≤ f i) (one : ∀ i, i ∈ yes → f i = 1)
    (half : ∀ i, i ∉ no → 1/2 ≤ f i) (ok : OpenOrMet yes no C) :
    1 ≤ ∑ i ∈ C, f i := by
  rcases ok with ⟨i,hi,h⟩|⟨i,hi,j,hj,ne,a,b⟩
  · rw [← one i h]
    exact single_le_sum (fun i _ => nn i) hi
  · have sub : ({i,j} : Finset ℕ) ⊆ C := by
      intro l hl
      simp only [mem_insert,mem_singleton] at hl
      rcases hl with rfl|rfl
      · exact hi
      · exact hj
    have inc := sum_le_sum_of_subset_of_nonneg (f:=f) sub (fun i _ _ => nn i)
    rw [sum_insert (by simpa using ne),sum_singleton] at inc
    linarith only [inc,half i a,half j b]

/-- These two types of inequalities have a fractional solution exactly
when some consistent partial choice leaves no unit or empty clause unmet. -/
theorem stable_iff (hit miss : Finset (Finset ℕ)) :
    (∃ x, Relaxed hit miss x) ↔ ∃ yes no, Stable hit miss yes no := by
  classical
  constructor
  · rintro ⟨x,hx,h,k⟩
    refine ⟨{i | x i = 1},{i | x i = 0},?_,?_,?_⟩
    · exact Set.disjoint_left.mpr fun i a b =>
        one_ne_zero ((show x i = 1 from a).symm.trans b)
    · exact fun C hc => support (f:=x) (fun i => (hx i).2)
        (fun _ u => u) (fun _ u => u) (h C hc)
    · intro C hc
      refine support (f:=fun i => 1 - x i) (fun i => sub_le_self _ (hx i).1) ?_ ?_ (k C hc)
      · intro i a
        change x i = 0
        linarith
      · intro i a
        exact sub_eq_zero.mpr (show x i = 1 from a).symm
  · rintro ⟨yes,no,dis,h,k⟩
    let x (i : ℕ) : ℚ := if i ∈ yes then 1 else if i ∈ no then 0 else 1/2
    have bounds (i : ℕ) : 0 ≤ x i ∧ x i ≤ 1 := by unfold x; split_ifs <;> norm_num
    refine ⟨x,bounds,fun C hc => fill (fun i => (bounds i).1) ?_ ?_ (h C hc),
      fun C hc => fill (f:=fun i => 1-x i) (fun i => sub_nonneg.mpr (bounds i).2)
        ?_ ?_ (k C hc)⟩
    · intro i a
      simp [x,a]
    · intro i a
      simp only [x, if_neg a]
      split <;> norm_num
    · intro i a
      have b : i ∉ yes := fun hi => Set.disjoint_left.mp dis hi a
      simp [x,a,b]
    · intro i a
      simp only [x,if_neg a]
      split <;> norm_num

theorem halves {hit miss : Finset (Finset ℕ)}
    (h : ∀ C ∈ hit, 2 ≤ C.card) (k : ∀ C ∈ miss, 2 ≤ C.card) :
    Relaxed hit miss (fun _ => 1/2) := by
  refine ⟨fun _ => by norm_num,?_,?_⟩
  · intro C hc
    have a : (2:ℚ) ≤ C.card := by exact_mod_cast h C hc
    rw [sum_const,nsmul_eq_mul]
    linarith
  · intro C hc
    have a : (2:ℚ) ≤ C.card := by exact_mod_cast k C hc
    rw [sum_const,nsmul_eq_mul]
    linarith

#print axioms support
#print axioms fill
#print axioms stable_iff
#print axioms halves
end Gap287.G23a.Linear
