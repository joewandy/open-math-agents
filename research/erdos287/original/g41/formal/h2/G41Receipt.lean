import G41Sloan

namespace Gap287.G41.Receipt
open Finset OMA.R_Erdos287_erdos_287_R1_H2_R3_H3_R2_H2_R1
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000
set_option exponentiation.threshold 50000

def bottom : ℕ := 1053741 * 2^16970 / 1000000
scoped notation "originalTop" =>
  ((2 : ℕ) ^ (2 ^ (262144 * (145 * 2^95000000000)^8 - 2)) * 2 ^ ((145 * 2^95000000000)^10))
def cut : ℕ := Family.threshold (Family.exponent 4083 4079)

def Mass (A B : ℕ) : Prop :=
  (Icc 2 B).lcm id ≤ (∑ n ∈ Icc A B, (Icc 2 B).lcm id / n)

def Row (B p : ℕ) : ℕ :=
  ∑ j ∈ Icc 1 (B/p), (Icc 1 (B/p)).lcm id / j

def Candidate (A B : ℕ) : Prop :=
  ∃ S : Finset ℕ, S ⊆ Icc A B ∧
    (∀ j : ℕ, A ≤ j → j+1 ≤ B → j ∈ S ∨ j+1 ∈ S) ∧
    (∀ y ∈ S, ∀ p : ℕ, Nat.Prime p → p ∣ y → p ≤ Row B p) ∧
    (∀ p ∈ (Icc 2 B).filter Nat.Prime,
      p ≤ Row B p → p ∣ ∑ n ∈ S, (Icc 2 B).lcm id / n)

def Below (u : ℕ) : Prop :=
  ∀ A B : ℕ, 2 ≤ A → A ≤ B → bottom < B → B < u → Mass A B → ¬ Candidate A B

theorem exactTarget : H2 ↔ Below originalTop := Iff.rfl

private lemma compareTop (n : ℕ) (h : 2 ≤ n) :
    n < 262144 * (145*n)^8 - 2 := by
  have p : 0 < 145*n := by omega
  have v : 145*n ≤ (145*n)^8 := by
    simpa using Nat.pow_le_pow_right p (by decide : 1 ≤ 8)
  omega

private lemma topTower (r a d : ℕ) (hr : r < a) :
    Family.threshold r < 2^(2^a : ℕ) * 2^d := by
  have u := Nat.pow_lt_pow_right (by decide : 1 < 2) hr
  have p : 0 < 2^d := pow_pos (by decide) _
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) u).trans_le
    (by simpa using Nat.mul_le_mul_left (2^(2^a : ℕ)) p)

theorem belowTop : cut < originalTop := by
  refine topTower (Family.exponent 4083 4079) (262144 * (145 * 2^95000000000)^8 - 2) ((145 * 2^95000000000)^10) ?_
  have aux (n : ℕ) (v : 8191 ≤ n) :
      Family.exponent 4083 4079 < 262144 * (145 * 2^n)^8 - 2 := by
    have h : Family.exponent 4083 4079 ≤ 2^8191 := by decide +kernel
    have u := Nat.pow_le_pow_right (by decide : 0 < 2) v
    exact (h.trans u).trans_lt (compareTop _
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ n)))
  exact aux 95000000000 (by decide)

private lemma lower (r : ℕ) (hr : 15 ≤ r) :
    bottom < Family.threshold r := by
  have e : 16971 ≤ 2^r :=
    (by decide : 16971 ≤ 2^15).trans (Nat.pow_le_pow_right (by decide) hr)
  refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide) e)
  unfold bottom
  apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 1000000)).2
  rw [show 16971 = 16970+1 by rfl, pow_succ (2:ℕ) 16970, mul_assoc, Nat.mul_comm 1053741]
  exact Nat.mul_lt_mul_of_pos_left (by decide) (pow_pos (by decide) _)

theorem aboveBottom : bottom < cut := lower _ (by decide +kernel)

#print axioms exactTarget
#print axioms belowTop
#print axioms aboveBottom
end Gap287.G41.Receipt
