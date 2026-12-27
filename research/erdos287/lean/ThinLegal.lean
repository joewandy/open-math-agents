import CenterMass

/-!
Every deletion is even and interior. Both neighbours belong to the
original selection. This preserves coverage, endpoints, odd sites and
selected nondivisors, and distinct final corrections give distinct words.
-/

noncomputable section
namespace Gap287.G23.Thinning

open Finset Real
open scoped Classical


open Gap287.G23.Center

def eligible (m N Q : ℕ) (S : Finset ℕ) (n : ℕ) : Prop :=
  Even n ∧ n ∣ Q ∧ m < n ∧ n < N ∧ n ∈ S ∧ n-1 ∈ S ∧ n+1 ∈ S

def valid (m N Q : ℕ) (S V : Finset ℕ) : Prop :=
  V ⊆ S ∧ mass V = 1 ∧
  (∀ n, m ≤ n → n+1 ≤ N → n ∈ V ∨ n+1 ∈ V) ∧
  ∀ n ∈ S, (¬ n ∣ Q) ∨ (¬ Even n) ∨ n = m ∨ n = N → n ∈ V

def results (m N Q : ℕ) (S : Finset ℕ) :=
  S.powerset.filter (valid m N Q S)

variable {m N Q : ℕ} {S D A U W : Finset ℕ}

theorem consecutive {n : ℕ} (a : Even n) (b : Even (n+1)) : False := by
  rw [Nat.even_iff] at a b
  omega

theorem coverage (covers : ∀ n, m ≤ n → n+1 ≤ N → n ∈ S ∨ n+1 ∈ S)
    (sites : ∀ n ∈ D, eligible m N Q S n) :
    ∀ n, m ≤ n → n+1 ≤ N → n ∈ S \ D ∨ n+1 ∈ S \ D := by
  intro n lo hi
  by_cases h : n ∈ D
  · obtain ⟨e,_,_,_,_,_,r⟩ := sites n h
    exact Or.inr (mem_sdiff.mpr ⟨r,fun d => consecutive e (sites _ d).1⟩)
  by_cases g : n+1 ∈ D
  · obtain ⟨e,_,_,_,_,l,_⟩ := sites _ g
    rw [Nat.add_sub_cancel] at l
    exact Or.inl (mem_sdiff.mpr ⟨l,h⟩)
  exact (covers n lo hi).imp (fun i => mem_sdiff.mpr ⟨i,h⟩)
    (fun i => mem_sdiff.mpr ⟨i,g⟩)

theorem deletion (covers : ∀ n, m ≤ n → n+1 ≤ N → n ∈ S ∨ n+1 ∈ S)
    (sites : ∀ n ∈ D, eligible m N Q S n) (excess : mass D = mass S - 1) :
    valid m N Q S (S \ D) := by
  have sub : D ⊆ S := fun n hn => (sites n hn).2.2.2.2.1
  have add : mass (S \ D) + mass D = mass S := sum_sdiff sub
  refine ⟨sdiff_subset,by linarith only [add,excess],coverage covers sites,?_⟩
  intro n hn keep
  refine mem_sdiff.mpr ⟨hn,fun hd => ?_⟩
  obtain ⟨e,d,l,r,_⟩ := sites n hd
  rcases keep with h|h|h|h
  · exact h d
  · exact h e
  · exact l.ne h.symm
  · exact r.ne h

theorem recover (a : A ⊆ S) (dis : Disjoint U A) (w : W ⊆ A) :
    A \ (S \ (U ∪ W)) = W := by
  ext n
  simp only [mem_sdiff,mem_union]
  constructor
  · intro h
    by_contra no
    exact h.2 ⟨a h.1,fun r => r.elim (disjoint_left.mp dis.symm h.1) no⟩
  · exact fun h => ⟨w h,fun b => b.2 (Or.inr h)⟩

theorem correction_count (covers : ∀ n, m ≤ n → n+1 ≤ N → n ∈ S ∨ n+1 ∈ S)
    (reserve : ∀ n ∈ A, eligible m N Q S n)
    (coarse : ∀ n ∈ U, eligible m N Q S n) (dis : Disjoint U A) :
    #(representations A (mass S - 1 - mass U)) ≤ #(results m N Q S) := by
  have a : A ⊆ S := fun n hn => (reserve n hn).2.2.2.2.1
  have inside (W) (h : W ∈ representations A (mass S - 1 - mass U)) : W ⊆ A :=
    mem_powerset.mp (mem_filter.mp h).1
  apply card_le_card_of_injOn (fun W => S \ (U ∪ W))
  · intro W h
    have w := inside W h
    have e : mass W = mass S - 1 - mass U := (mem_filter.mp h).2
    have eq : mass (U ∪ W) = mass U + mass W := sum_union (Disjoint.mono_right w dis)
    have sites : ∀ n ∈ U ∪ W, eligible m N Q S n := by
      intro n hn
      exact (mem_union.mp hn).elim (coarse n) (fun r => reserve n (w r))
    exact mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,
      deletion covers sites (by linarith only [eq,e])⟩
  · intro W h V g eq
    have r := congrArg (fun D => A \ D) eq
    exact (recover a dis (inside W h)).symm.trans (r.trans (recover a dis (inside V g)))

#print axioms consecutive
#print axioms coverage
#print axioms deletion
#print axioms recover
#print axioms correction_count
end Gap287.G23.Thinning
end
