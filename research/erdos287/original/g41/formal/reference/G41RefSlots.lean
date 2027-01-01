import G41Univariate

/-! Left positions share their short or long coordinate with the right
row except at marks. Unused entries on the right carry exactly one. -/
noncomputable section
namespace Gap287.G41.Slots
open Finset Univariate
open scoped Classical

abbrev Idx (k : ℕ) := Fin k × Bool
abbrev Row (k : ℕ) := Fin k → ℕ
abbrev Tuple (k : ℕ) := Idx k → ℕ

variable {k : ℕ}

def label (E : Finset ℕ) (l r : Option ℕ) (t : Idx k) : Kind :=
  let i := t.1.val
  if i ∈ E then
    if (if t.2 then r else l) = some i then .long else .marked
  else if t.2 then .unit
  else if l = some i then (if r = some i then .long else .mixed)
  else if r = some i then .mixed else .ordinary

def L (k : ℕ) (l : Option ℕ) : Finset (Idx k) :=
  univ.filter fun t => t.2 = false ∧ l ≠ some t.1.val
def A (k : ℕ) (E : Finset ℕ) (r : Option ℕ) : Finset (Idx k) :=
  univ.filter fun t => (t.2 = true ↔ t.1.val ∈ E) ∧ r ≠ some t.1.val
def left (x : Tuple k) : Row k := fun i => x (i,false)
def right (E : Finset ℕ) (x : Tuple k) : Row k := fun i => x (i,decide (i.val ∈ E))
def pack (E : Finset ℕ) (m n : Row k) : Tuple k :=
  fun t => if t.2 then (if t.1.val ∈ E then n t.1 else 1) else m t.1

variable (a : Main.Data) (E : Finset ℕ) (l r : Option ℕ)
def small (i : Idx a.b.k) := exactSet a (label E l r i)
def large (i : Idx a.b.k) := upper a (label E l r i)
def w (i : Idx a.b.k) := wt a (label E l r i)
def base := Truncation.total (small a E l r) (w a E l r)
def top := Truncation.total (large a E l r) (w a E l r)
def kept := Truncation.kept (small a E l r) a.v (L a.b.k l) (A a.b.k E r)
def mass := Truncation.retained (small a E l r) (w a E l r) a.v (L a.b.k l) (A a.b.k E r)

end Gap287.G41.Slots
