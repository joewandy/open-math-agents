import SecondDigit
import MersenneProofs

/-! Three disjoint closed intervals for the original gap conjecture. -/

namespace Gap287.G23
set_option exponentiation.threshold 50000

theorem window19937 : Jump.Range (2^19937) (2718 * 2^19937 / 1000) :=
  mersenne_range (by decide) prime19937

theorem window21701 : Jump.Range (2^21701) (2718 * 2^21701 / 1000) :=
  mersenne_range (by decide) prime21701

theorem window23209 : Jump.Range (2^23209) (2718 * 2^23209 / 1000) :=
  mersenne_range (by decide) prime23209

private theorem high_enough {k : ℕ} (hk : 0 < k) :
    23211 ≤ 2 ^ (4096 * k^10 : ℕ) := by
  have h : 0 < k^10 := pow_pos hk _
  exact (show 23211 ≤ (2:ℕ)^15 by decide).trans
    (Nat.pow_le_pow_right (by decide) (by omega))

/-- Exact comparison to the open interval used in G21. The conclusion
is for the original maximum gap, with no independent-row assertion. -/
theorem middle_general (t : ℕ) {a M : ℕ}
    (ha : a = 19937 ∨ a = 21701 ∨ a = 23209)
    (hl : 2^a ≤ M) (hu : M ≤ 2718 * 2^a / 1000) :
    1116544 * 2^13475 < 1000000 * M ∧
    M < 2 ^ (2 ^ (4096 * (145 * 2^t)^10)) ∧
    Jump.SafeAt M := by
  have lower : 2^19937 ≤ M :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 19937 ≤ a)).trans hl
  have upper : M ≤ 2718 * 2^23209 / 1000 :=
    hu.trans (Nat.div_le_div_right (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) (by omega : a ≤ 23209))))
  refine ⟨lt_of_lt_of_le (b := 1000000 * 2^19937) (by decide +kernel)
    (Nat.mul_le_mul_left _ lower), ?_, ?_⟩
  · exact lt_of_le_of_lt upper
      (lt_of_lt_of_le (b := 2^23211) (by decide +kernel)
        (Nat.pow_le_pow_right (by decide) (high_enough
          (Nat.mul_pos (by decide) (pow_pos (by decide) _)))))
  · rcases ha with rfl | rfl | rfl
    · exact window19937 M hl hu
    · exact window21701 M hl hu
    · exact window23209 M hl hu
theorem original_middle {a M : ℕ}
    (ha : a = 19937 ∨ a = 21701 ∨ a = 23209)
    (hl : 2^a ≤ M) (hu : M ≤ 2718 * 2^a / 1000) :
    1116544 * 2^13475 < 1000000 * M ∧
    M < 2 ^ (2 ^ (4096 * (145 * 2^400000000000)^10)) ∧
    Jump.SafeAt M :=
  middle_general 400000000000 ha hl hu


#print axioms window19937
#print axioms window21701
#print axioms window23209
#print axioms original_middle
end Gap287.G23
