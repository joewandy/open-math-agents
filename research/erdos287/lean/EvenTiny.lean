import Mathlib

/-! Small residue certificates. Each target has at most four summands.
The numbers are residues for the roots, before cubing and taking inverses. -/

noncomputable section
namespace Gap287.G23.EvenPower
open Finset
open scoped Classical

def code2 (i : ℕ) : Finset ℕ :=
  match i with
  | 1 => {1}
  | 2 => {3,7}
  | 3 => {3}
  | 4 => {1,3}
  | 5 => {5}
  | 6 => {1,5}
  | 7 => {7}
  | _ => ∅

def code3 (i : ℕ) : Finset ℕ :=
  match i with
  | 1 => {10}
  | 2 => {4,16}
  | 3 => {4,10,16}
  | 4 => {4,10,16,28}
  | 5 => {2,8,14,32}
  | 6 => {2,8,20}
  | 7 => {2,20}
  | 8 => {14}
  | 9 => {2,4}
  | 10 => {16}
  | 11 => {4,22}
  | 12 => {4,10,22}
  | 13 => {4,10,16,34}
  | 14 => {2,8,14,20}
  | 15 => {2,8,26}
  | 16 => {2,8}
  | 17 => {2}
  | 18 => {2,10}
  | 19 => {4}
  | 20 => {4,10}
  | 21 => {4,10,28}
  | 22 => {4,10,16,22}
  | 23 => {2,8,14,26}
  | 24 => {2,8,14}
  | 25 => {2,14}
  | 26 => {8}
  | _ => ∅

theorem eight (i : Fin 8) :
    (∀ j ∈ code2 i, j < 8 ∧ ¬ 2 ∣ j) ∧
    (∑ j ∈ code2 i, ((j:ZMod 8)^3)⁻¹) = (i.val:ZMod 8) := by
  fin_cases i <;> decide +kernel

theorem twenty_seven (i : Fin 27) :
    (∀ j ∈ code3 i, j < 54 ∧ ¬ 3 ∣ j ∧ 2 ∣ j) ∧
    (∑ j ∈ code3 i, ((j:ZMod 27)^3)⁻¹) = (i.val:ZMod 27) := by
  fin_cases i <;> decide +kernel

end Gap287.G23.EvenPower
end
