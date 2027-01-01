import Mathlib.Tactic.DeriveFintype
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

/-! The fixed coordinates of a marked Rosser block. The short word
is one product. The late word keeps a distinct position for each prime.
Two auxiliary coordinates allow splitting the auxiliary modulus. -/
noncomputable section
namespace Gap287.G41.Slot
open Finset
open scoped Classical

inductive Pos (m l : ℕ) where
  | shared
  | extra
  | short
  | mark (i : Fin m)
  | long (j : Fin l)
  deriving Fintype, DecidableEq

inductive Test (ι : Type) where
  | lt (i j : ι)
  | ne (i j : ι)
  | prod (A : ι → ℕ) (D : ℝ) (take : Bool)

variable {ι : Type} [Fintype ι]

def Test.holds (p : ι → ℕ) : Test ι → Prop
  | .lt i j => p i < p j
  | .ne i j => p i ≠ p j
  | .prod A D true => ((∏ i, p i ^ A i:ℕ):ℝ) < D
  | .prod A D false => ¬ ((∏ i, p i ^ A i:ℕ):ℝ) < D

def Test.bounded (N : ℝ) : Test ι → Prop
  | .lt _ _ => True
  | .ne _ _ => True
  | .prod A D _ => 1 < D ∧ D ≤ N ∧ ∑ i, A i ≤ 10^18 + 2

def Holds (l : List (Test ι)) (p : ι → ℕ) : Prop :=
  ∀ t ∈ l, t.holds p

def Bounded (l : List (Test ι)) (N : ℝ) : Prop :=
  l.length ≤ 10^18 ∧ ∀ t ∈ l, t.bounded N

theorem holds_append (a b : List (Test ι)) (p : ι → ℕ) :
    Holds (a ++ b) p ↔ Holds a p ∧ Holds b p := by
  simp only [Holds,List.forall_mem_append]

def marks (m l : ℕ) : List (Pos m l) := List.ofFn Pos.mark
def longs (m l : ℕ) : List (Pos m l) := List.ofFn Pos.long
def slots (m l : ℕ) : List (Pos m l) := marks m l ++ longs m l
def all (m l : ℕ) : List (Pos m l) := [.shared,.extra,.short] ++ slots m l

theorem marks_length (m l : ℕ) : (marks m l).length = m := by simp [marks]
theorem longs_length (m l : ℕ) : (longs m l).length = l := by simp [longs]
theorem slots_length (m l : ℕ) : (slots m l).length = m+l := by
  simp [slots,marks_length,longs_length]

#print axioms holds_append
end Gap287.G41.Slot
end
