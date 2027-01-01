import G41Model

/-! Two kinds of primewise pairing. A mark fixes the corresponding root
to be avoided. A blank owner means that the prime is absent in that row. -/
noncomputable section
namespace Gap287.G41.Local
open Finset Real Rounding
open scoped Classical
set_option maxHeartbeats 2000000

variable {k : ℕ}

def active (E : Finset ℕ) (a : Option (Fin k)) :=
  match a with
  | none => none
  | some i => if i.val ∈ E then none else some i

def factor (p : ℕ) (a : Option (Fin k)) : ℝ :=
  if a = none then 1 else 1/(p:ℝ)

def root (E : Finset ℕ) (p : ℕ) (a : Option (Fin k)) : ℝ :=
  if active E a = none then 0 else 1/((p:ℝ)-E.card)

def joint (E : Finset ℕ) (p : ℕ) (a b : Option (Fin k)) : ℝ :=
  factor p a * factor p b - factor p a * root E p b -
    root E p a * factor p b + if active E a = active E b then root E p a else 0

def model (k : ℕ) (V : ℝ) (R : ℕ) (E : Finset ℕ) (l r : Option ℕ) : ℝ :=
  ∑ m ∈ Polynomial.rows k V R l, ∑ n ∈ Polynomial.rows k V R r,
    rowWeight V l m * rowWeight V r n *
      ∏ p ∈ support m ∪ support n, joint E p (owner m p) (owner n p)

end Gap287.G41.Local
