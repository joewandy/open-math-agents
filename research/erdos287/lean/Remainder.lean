import Resolution
import Closing

/-!
Final accounting. The original gap question and the stronger row
question are restricted separately to the two remaining open intervals.
-/

namespace Gap287.G24.Final
open G23
set_option maxRecDepth 4500
set_option maxHeartbeats 0
set_option exponentiation.threshold 80000

def Missing (M : ℕ) : Prop :=
  (U < M ∧ M < Contact.lower) ∨ (Contact.upper < M ∧ M < (2 ^ (2 ^ (4096 * (145 * 2^400000000000)^10))))

theorem height (z : ℕ) : (2:ℕ)^34000 < 2^(2^(4096*(145*2^z)^10)) := by
  have h1 : 0 < (145 * 2^z:ℕ)^10 :=
    pow_pos (Nat.mul_pos (by decide) (pow_pos (by decide) _)) _
  have h2 : 16 ≤ 4096*(145 * 2^z:ℕ)^10 :=
    le_trans (by decide : 16 ≤ 4096*1) (Nat.mul_le_mul_left 4096 h1)
  have h3 : 34000 < 2^(4096*(145 * 2^z:ℕ)^10) :=
    lt_of_lt_of_le (by decide : 34000 < (2:ℕ)^16) (Nat.pow_le_pow_right (by decide) h2)
  exact Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) h3

theorem endpoints : U < Contact.lower ∧ Contact.lower < Contact.upper ∧ Contact.upper < (2 ^ (2 ^ (4096 * (145 * 2^400000000000)^10))) :=
  ⟨Contact.genuine.1, Contact.genuine.2.1,
    lt_of_le_of_lt Contact.genuine.2.2.1 (height 400000000000)⟩

theorem within {M : ℕ} (caseM : Missing M) : U < M ∧ M < (2 ^ (2 ^ (4096 * (145 * 2^400000000000)^10))) := by
  obtain ⟨a,b,d⟩ := endpoints
  rcases caseM with ⟨l,h⟩ | ⟨l,h⟩
  · exact ⟨l,(h.trans b).trans d⟩
  · exact ⟨(a.trans b).trans l,h⟩

theorem split {M : ℕ} (lo : U < M) (hi : M < (2 ^ (2 ^ (4096 * (145 * 2^400000000000)^10)))) :
    Missing M ∨ (Contact.lower ≤ M ∧ M ≤ Contact.upper) := by
  rcases lt_or_ge M Contact.lower with h | h
  · exact .inl (.inl ⟨lo,h⟩)
  rcases le_or_gt M Contact.upper with g | g
  · exact .inr ⟨h,g⟩
  · exact .inl (.inr ⟨g,hi⟩)

theorem actual : (type_of% @Erdos287.erdos_287) ↔ ∀ M, Missing M → Jump.SafeAt M := by
  refine G24.original_iff.trans ⟨?_, ?_⟩
  · intro proof M caseM
    exact proof M (within caseM).1 (within caseM).2
  · intro proof M lo hi
    rcases split lo hi with x | ⟨a,b⟩
    · exact proof M x
    · exact Contact.original M a b

theorem location (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ)
    (mono : StrictMono s) (first : 1 < s ⟨0, by omega⟩)
    (mass : ∑ i : Fin k, 1 / (s i : ℝ) = 1)
    (gap : Erdos287.max_gap k s < 3) : Missing (s ⟨k-1,by omega⟩) := by
  obtain ⟨lo,hi⟩ := G24.location k hk s mono first mass gap
  rcases split lo hi with h | ⟨a,b⟩
  · exact h
  · exact (gap.not_ge (Contact.original _ a b k hk s mono first mass rfl)).elim

def Independent : Prop :=
  ∀ A M : ℕ, 2 ≤ A → A ≤ M → Missing M →
    1 ≤ (∑ n ∈ Finset.Icc A M, 1 / (n : ℝ)) → LocalRange.Independent A M

theorem restrict : LocalRange.Remaining U ↔ Independent := by
  constructor
  · intro proof A M first order caseM mass
    exact proof A M first order (within caseM).1 (within caseM).2 mass
  · intro proof A M first order lo hi mass
    rcases split lo hi with h | ⟨a,b⟩
    · exact proof A M first order h mass
    · exact Contact.independent a b first mass

theorem h4 : OMA.R_Erdos287_erdos_287_R1_H2_R3_H3_R1.H4 ↔ Independent :=
  G24.h4_iff.trans restrict

theorem sloan : OMA.R_Erdos287_erdos_287_R1_H2_R3.H3 ↔ Independent :=
  G24.sloan_iff.trans restrict

theorem sufficient (h : Independent) : type_of% @Erdos287.erdos_287 :=
  G24.original_iff.mpr (G24.middle_of_independent (restrict.mpr h))

#print axioms height
#print axioms endpoints
#print axioms within
#print axioms split
#print axioms actual
#print axioms location
#print axioms restrict
#print axioms h4
#print axioms sloan
#print axioms sufficient
end Gap287.G24.Final
