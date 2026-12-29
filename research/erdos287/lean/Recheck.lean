import Remainder

/-!
Expose the endpoints and exact quantifiers after a fresh import.
Neither direction is allowed to assume an unproved prime-supply estimate.
-/
open Gap287 Gap287.G24

set_option maxRecDepth 4500
set_option exponentiation.threshold 80000

example : 5^24 * 2^16945 < 12196*(1+Contact.stride) ∧
    12196*(1+Contact.stride) < 12220*(1+Contact.stride) ∧
    12220*(1+Contact.stride) < 2 ^ (2 ^ (4096 * (145 * 2^400000000000)^10)) :=
  Final.endpoints

example : (type_of% @Erdos287.erdos_287) ↔
    ∀ M : ℕ, ((5^24 * 2^16945 < M ∧ M < 12196*(1+Contact.stride)) ∨
      (12220*(1+Contact.stride) < M ∧ M < 2 ^ (2 ^ (4096 * (145 * 2^400000000000)^10)))) →
      ∀ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ),
        StrictMono s → 1 < s ⟨0, by omega⟩ →
        ∑ i : Fin k, 1 / (s i : ℝ) = 1 →
        s ⟨k-1, by omega⟩ = M → 3 ≤ Erdos287.max_gap k s :=
  Final.actual

example : OMA.R_Erdos287_erdos_287_R1_H2_R3_H3_R1.H4 ↔
    ∀ A M : ℕ, 2 ≤ A → A ≤ M →
      ((5^24 * 2^16945 < M ∧ M < 12196*(1+Contact.stride)) ∨
      (12220*(1+Contact.stride) < M ∧ M < 2 ^ (2 ^ (4096 * (145 * 2^400000000000)^10)))) →
      1 ≤ (∑ n ∈ Finset.Icc A M, 1 / (n : ℝ)) → G23.LocalRange.Independent A M :=
  Final.h4

example : OMA.R_Erdos287_erdos_287_R1_H2_R3.H3 ↔ Final.Independent :=
  Final.sloan

example (independent : Final.Independent) : (type_of% @Erdos287.erdos_287) :=
  Final.sufficient independent

#print axioms Gap287.G24.Final.height
#print axioms Gap287.G24.Final.endpoints
#print axioms Gap287.G24.Final.within
#print axioms Gap287.G24.Final.split
#print axioms Gap287.G24.Final.actual
#print axioms Gap287.G24.Final.location
#print axioms Gap287.G24.Final.restrict
#print axioms Gap287.G24.Final.h4
#print axioms Gap287.G24.Final.sloan
#print axioms Gap287.G24.Final.sufficient
