import Erdos287.DivisorTuples

/-! Exact telescoping along the distinct positive scales of a finite sum.
Neither the number of scales nor their smallest spacing enters the bound. -/
noncomputable section
namespace Gap287.G41.Double
open Finset
open scoped Classical
set_option maxHeartbeats 1800000

namespace Stages
variable {S : Finset ℝ} {x y : ℝ}

def top (S : Finset ℝ) := (insert 0 S).max' (insert_nonempty _ _)
def previous (S : Finset ℝ) (x : ℝ) := top (S.filter (· < x))
def width (S : Finset ℝ) (x : ℝ) := x - previous S x

theorem topLe (yp : 0 ≤ y) (b : ∀ x ∈ S, x ≤ y) : top S ≤ y := by
  apply Finset.max'_le
  intro x hx
  rcases mem_insert.mp hx with rfl | h
  · exact yp
  exact b _ h

theorem topEq (xp : 0 ≤ x) (h : x ∈ S) (b : ∀ y ∈ S, y ≤ x) : top S = x :=
  le_antisymm (topLe xp b) (le_max' _ _ (mem_insert_of_mem h))

theorem prevNonneg (S : Finset ℝ) (x : ℝ) : 0 ≤ previous S x :=
  le_max' _ _ (mem_insert_self _ _)

theorem prevLt (S : Finset ℝ) (xp : 0 < x) : previous S x < x := by
  have h : previous S x ∈ insert 0 (S.filter (· < x)) := max'_mem _ (insert_nonempty _ _)
  rcases mem_insert.mp h with h|h
  · exact h.trans_lt xp
  exact (mem_filter.mp h).2

theorem widthPos (S : Finset ℝ) (xp : 0 < x) : 0 < width S x :=
  sub_pos.mpr (prevLt S xp)

theorem addPrev (h : y < x) : previous (insert x S) y = previous S y := by
  unfold previous
  rw [filter_insert,ite_eq_right (not_lt_of_ge h.le)]


theorem all {G : Type*} [AddCommGroup G] (S : Finset ℝ) (p : ∀ x ∈ S, 0 < x)
    (f : ℝ → G) :
    (∑ x ∈ S, (f x - f (previous S x))) = f (top S) - f 0 := by
  induction S using Finset.induction_on_max with
  | empty => simp [top]
  | insert x S h ih =>
    have xp := p x (mem_insert_self _ _)
    have xn : x ∉ S := fun m => (h _ m).false
    have e : top (insert x S) = x := by
      apply topEq xp.le (mem_insert_self _ _)
      intro y hy
      rcases mem_insert.mp hy with rfl | a
      · exact le_rfl
      exact (h y a).le
    have u : previous (insert x S) x = top S := by
      unfold previous
      rw [filter_insert,ite_eq_right (lt_irrefl _),filter_true_of_mem h]
    rw [sum_insert xn,e,u]
    have w : (∑ y ∈ S, (f y - f (previous (insert x S) y))) =
        ∑ y ∈ S, (f y - f (previous S y)) :=
      sum_congr rfl fun y hy => by rw [addPrev (h _ hy)]
    rw [w,ih (fun y hy => p y (mem_insert_of_mem hy))]
    abel

theorem partialSum {G : Type*} [AddCommGroup G] (p : ∀ y ∈ S, 0 < y)
    (hx : x ∈ S) (f : ℝ → G) :
    (∑ y ∈ S, if y ≤ x then f y - f (previous S y) else 0) = f x - f 0 := by
  let T := S.filter (· ≤ x)
  have dt : ∀ y ∈ T, y ≤ x := fun _ h => (mem_filter.mp h).2
  have pt : ∀ y ∈ T, 0 < y := fun _ h => p _ (mem_filter.mp h).1
  have e : top T = x := topEq (p _ hx).le (mem_filter.mpr ⟨hx,le_rfl⟩) dt
  rw [← sum_filter]
  apply Eq.trans _ ((all T pt f).trans (by rw [e]))
  apply sum_congr rfl
  intro y hy
  have a : previous T y = previous S y := by
    unfold previous T
    congr 1
    ext z
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.le.trans (dt y hy)⟩,h.2⟩⟩
  rw [a]

theorem widthSum (p : ∀ x ∈ S, 0 < x) (yp : 0 ≤ y) (b : ∀ x ∈ S, x ≤ y) :
    (∑ x ∈ S, width S x) ≤ y := by
  have e := all S p id
  simp only [id_eq,sub_zero] at e
  exact e.trans_le (topLe yp b)

#print axioms partialSum
#print axioms widthSum
end Stages
end Gap287.G41.Double
