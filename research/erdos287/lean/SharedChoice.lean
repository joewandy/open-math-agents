import Mathlib

/-! A rational infeasibility certificate can test requirements on the same
selection of denominators. The first three fields carry the contradiction.
The fourth makes the input match the sparse output in OpenAI family 380. -/

namespace Gap287.G23a.Linear
open Matrix Finset
variable {m d : ℕ}

def Certificate (A : Matrix (Fin m) (Fin d) ℚ) (b y : Fin m → ℚ) : Prop :=
  0 ≤ y ∧ A.transpose *ᵥ y = 0 ∧ b ⬝ᵥ y < 0 ∧
    (Finset.univ.filter fun i => y i ≠ 0).card ≤ A.rank + 1

theorem impossible {A : Matrix (Fin m) (Fin d) ℚ} {b y : Fin m → ℚ}
    (cert : Certificate A b y) (x : Fin d → ℚ) : ¬ A *ᵥ x ≤ b := by
  rintro ok
  have bound : (A *ᵥ x) ⬝ᵥ y ≤ b ⬝ᵥ y :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (ok i) (cert.1 i)
  have balance := cert.2.1
  rw [mulVec_transpose] at balance
  rw [dotProduct_comm,dotProduct_mulVec,balance,zero_dotProduct] at bound
  exact cert.2.2.1.not_ge bound

/-- Input rows may be arbitrary rational inequalities. The user of the method
must show that the same encoding of each admissible object meets every row. -/
theorem exclude {α : Type*} {A : Matrix (Fin m) (Fin d) ℚ} {b y : Fin m → ℚ}
    (cert : Certificate A b y) (valid : α → Prop) (encode : α → Fin d → ℚ)
    (transfer : ∀ s, valid s → A *ᵥ encode s ≤ b) : ∀ s, ¬valid s :=
  fun s h => impossible cert _ (transfer s h)

/-- Four selection bits in the order 13, 14, 21, 22.
Rows impose two exclusions, two gap requirements, and one joint choice. -/
def L : Matrix (Fin 5) (Fin 4) ℚ :=
  !![1, 0, 0, 0;
     0, 0, 0, 1;
    -1,-1, 0, 0;
     0, 0,-1,-1;
     0, 1, 1, 0]

def rhs : Fin 5 → ℚ := ![0,0,-1,-1,1]

theorem five_rows : Certificate L rhs (fun _ => 1) := by
  refine ⟨fun _ => zero_le_one,?_,?_,?_⟩
  · ext i
    fin_cases i <;> norm_num [L,mulVec,dotProduct,Fin.sum_univ_succ]
  · norm_num [rhs,dotProduct,Fin.sum_univ_succ]
  · let B : Matrix (Fin 4) (Fin 5) ℚ :=
      !![ 1, 0, 0, 0, 0;
         -1, 0,-1, 0, 0;
          0,-1, 0,-1, 0;
          0, 1, 0, 0, 0]
    have inv : B * L = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [B,L,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_succ]
    have h := rank_mul_le_right B L
    rw [inv,rank_one,Fintype.card_fin] at h
    simp
    omega

/-- Drop any single inequality and even a binary solution exists.
This is irredundancy for the displayed system, not existence of a unit sum. -/
theorem every_row_needed (k : Fin 5) :
    ∃ x : Fin 4 → ℚ, (∀ i, x i = 0 ∨ x i = 1) ∧
      ∀ j, j ≠ k → (L *ᵥ x) j ≤ rhs j := by
  let X : Matrix (Fin 5) (Fin 4) ℚ :=
    !![1,0,1,0;
       0,1,0,1;
       0,0,1,0;
       0,1,0,0;
       0,1,1,0]
  refine ⟨X k,?_,?_⟩
  · intro i
    fin_cases k <;> fin_cases i <;> norm_num [X]
  · intro j
    fin_cases k <;> fin_cases j <;>
      norm_num [L,X,rhs,mulVec,dotProduct,Fin.sum_univ_succ]

#print axioms impossible
#print axioms exclude
#print axioms five_rows
#print axioms every_row_needed
end Gap287.G23a.Linear
