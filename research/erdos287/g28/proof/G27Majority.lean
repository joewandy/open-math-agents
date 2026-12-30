import G27Projection

/-! A majority agrees with one of its three inputs on any two coordinates.
The witnessing input can depend on the pair. -/

namespace Gap287.G27

open Finset

def fixedUnit (M : ℕ) (S : Finset ℕ) : Prop :=
  2 ∈ S ∧ M ∈ S ∧ (∀ n ∈ S, 2 ≤ n ∧ n ≤ M) ∧ rs S = 1

def majority (A B C : Finset ℕ) : Finset ℕ :=
  (A ∩ B) ∪ (A ∩ C) ∪ (B ∩ C)

def majorityBit (x y z : Prop) : Prop := ((x ∧ y) ∨ (x ∧ z)) ∨ (y ∧ z)

private theorem memMajority {n : ℕ} {A B C : Finset ℕ} :
    n ∈ majority A B C ↔ majorityBit (n ∈ A) (n ∈ B) (n ∈ C) := by
  simp only [majority, mem_union, mem_inter, majorityBit]

private theorem twoAgree (x y z : Prop) :
    let u := majorityBit x y z
    (u = x ∧ u = y) ∨ (u = x ∧ u = z) ∨ (u = y ∧ u = z) := by
  by_cases hx : x <;> by_cases hy : y <;> by_cases hz : z <;>
    simp [majorityBit, hx, hy, hz]

/-- The two sets of agreeing voters overlap, so one input satisfies both bits. -/
private theorem binaryClosed (R : Prop → Prop → Prop) {x y z u v w : Prop}
    (a : R x u) (b : R y v) (c : R z w) :
    R (majorityBit x y z) (majorityBit u v w) := by
  have first := twoAgree x y z
  have second := twoAgree u v w
  grind

/-- The majority retains the endpoints and bounds. Each pair of its membership
bits is realized by a single exact word with the same endpoints. -/
theorem majorityPairs {M : ℕ} {A B C : Finset ℕ}
    (a : fixedUnit M A) (b : fixedUnit M B) (c : fixedUnit M C) :
    let Y := majority A B C
    2 ∈ Y ∧ M ∈ Y ∧ (∀ n ∈ Y, 2 ≤ n ∧ n ≤ M) ∧
      ∀ i j : ℕ, ∃ S, fixedUnit M S ∧ (i ∈ Y ↔ i ∈ S) ∧ (j ∈ Y ↔ j ∈ S) := by
  let Y := majority A B C
  have pairs : ∀ i j : ℕ, ∃ S, fixedUnit M S ∧
      (i ∈ Y ↔ i ∈ S) ∧ (j ∈ Y ↔ j ∈ S) := by
    intro i j
    simp only [Y, memMajority]
    exact binaryClosed (fun x y ↦ ∃ S, fixedUnit M S ∧ (x ↔ i ∈ S) ∧ (y ↔ j ∈ S))
      ⟨A, a, Iff.rfl, Iff.rfl⟩ ⟨B, b, Iff.rfl, Iff.rfl⟩ ⟨C, c, Iff.rfl, Iff.rfl⟩
  obtain ⟨S, s, lo, hi⟩ := pairs 2 M
  refine ⟨lo.mpr s.1, hi.mpr s.2.1, ?_, pairs⟩
  intro n hn
  obtain ⟨T, t, eq, _⟩ := pairs n n
  exact t.2.2.1 n (eq.mp hn)

/-- A visible assignment X is the projection of a satisfying assignment on V.
The index type E ranges over an arbitrary family of binary relations.
Repeated variables allow unary constraints and coordinates can be identified. -/
def binaryProjection {I V E : Type*} (coord : I → V) (left right : E → V)
    (allowed : E → Prop → Prop → Prop) (X : I → Prop) : Prop :=
  ∃ w : V → Prop, (∀ i, X i ↔ w (coord i)) ∧
    ∀ e, allowed e (w (left e)) (w (right e))

/-- Take the majority on all coordinates, including the hidden ones. -/
theorem majorityProjection {I V E : Type*} {coord : I → V} {left right : E → V}
    {allowed : E → Prop → Prop → Prop} {X Y Z : I → Prop}
    (a : binaryProjection coord left right allowed X)
    (b : binaryProjection coord left right allowed Y)
    (c : binaryProjection coord left right allowed Z) :
    binaryProjection coord left right allowed (fun i ↦ majorityBit (X i) (Y i) (Z i)) := by
  obtain ⟨u, hx, hu⟩ := a
  obtain ⟨v, hy, hv⟩ := b
  obtain ⟨w, hz, hw⟩ := c
  refine ⟨fun k ↦ majorityBit (u k) (v k) (w k), ?_, ?_⟩
  · intro i
    simp only [hx i, hy i, hz i]
  · exact fun e ↦ binaryClosed (allowed e) (hu e) (hv e) (hw e)

/-- A failed majority rules out equivalence even when the model only needs
to agree on candidate sets with the correct endpoints and range. -/
theorem noBinaryFixedUnit {M : ℕ} {A B C : Finset ℕ}
    (a : fixedUnit M A) (b : fixedUnit M B) (c : fixedUnit M C)
    (bad : ¬ fixedUnit M (majority A B C)) {I V E : Type*}
    (index : I → ℕ) (coord : I → V) (left right : E → V)
    (allowed : E → Prop → Prop → Prop) :
    ¬ ∀ S : Finset ℕ, 2 ∈ S → M ∈ S → (∀ n ∈ S, 2 ≤ n ∧ n ≤ M) →
      (fixedUnit M S ↔ binaryProjection coord left right allowed (fun i ↦ index i ∈ S)) := by
  intro model
  have project (S : Finset ℕ) (s : fixedUnit M S) :
      binaryProjection coord left right allowed (fun i ↦ index i ∈ S) :=
    (model S s.1 s.2.1 s.2.2.1).mp s
  obtain ⟨lo, hi, bounds, _⟩ := majorityPairs a b c
  apply bad
  apply (model _ lo hi bounds).mpr
  simpa only [memMajority] using majorityProjection (project A a) (project B b) (project C c)

#print axioms majorityPairs
#print axioms majorityProjection
#print axioms noBinaryFixedUnit

end Gap287.G27
