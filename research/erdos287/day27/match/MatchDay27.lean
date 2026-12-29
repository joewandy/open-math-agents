import ExtendDay27
import OMAReductions.R_Erdos287_erdos_287_R1_H2_R3_H3_R2_H2_R1

/-! Check the public statement directly against the accepted H2. -/
namespace MatchDay27
open Finset

def Rest : Prop :=
  ∀ A B : ℕ, 2 ≤ A → A ≤ B →
    (5^24 * 2^16945) < B →
    B < ((2 : ℕ) ^ (2 ^ (262144 * (145 * 2^95000000000)^8 - 2)) * 2 ^ ((145 * 2^95000000000)^10)) →
    (Icc 2 B).lcm id ≤ (∑ n ∈ Icc A B, (Icc 2 B).lcm id / n) →
    ¬ ∃ S : Finset ℕ, S ⊆ Icc A B ∧
      (∀ j : ℕ, A ≤ j → j+1 ≤ B → j ∈ S ∨ j+1 ∈ S) ∧
      (∀ y ∈ S, ∀ p : ℕ, Nat.Prime p → p ∣ y →
        p ≤ ∑ j ∈ Icc 1 (B/p), (Icc 1 (B/p)).lcm id / j) ∧
      (∀ p ∈ (Icc 2 B).filter Nat.Prime,
        p ≤ (∑ j ∈ Icc 1 (B/p), (Icc 1 (B/p)).lcm id / j) →
        p ∣ ∑ n ∈ S, (Icc 2 B).lcm id / n)

theorem exact : OMA.R_Erdos287_erdos_287_R1_H2_R3_H3_R2_H2_R1.H2 ↔ Rest :=
  Gap287.Day27.middle_iff

#print axioms exact
end MatchDay27
