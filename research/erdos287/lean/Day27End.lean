import Day27Caps

/-!
The last E record of @sloan111's day 27 certificate, at exponent 16969.
Check the two primes again here at the larger cap. This proof covers
the entire final partial interval by one fixed pair of adjacent sites.
-/

namespace Gap287.G23.SLDay27

set_option maxRecDepth 150000
set_option maxHeartbeats 0
set_option exponentiation.threshold 40000

/-- Inclusive day 27 endpoint. Division in ℕ rounds down. -/
def X : ℕ := 1053741 * 2^16970 / 1000000

def coefficient : ℕ :=
  3961260235720942504380477586178142197438157394671853134645014854140224612591081214221905661358920323979562759938153927147520000

def p : ℕ := 1 + coefficient * 2^16536

def q : ℕ := 1 + (coefficient / 5395 * 5396) * 2^16536

theorem terminalP : p.Prime :=
  FinitePower.prime (e := 16536) (a := 257) (by decide +kernel)

theorem terminalQ : q.Prime :=
  FinitePower.prime (e := 16536) (a := 83) (by decide +kernel)

theorem floors : X / p = 11800 ∧ X / q = 11798 := by decide +kernel

theorem adjacent : 5395 * q + 1 = 5396 * p := by decide +kernel

theorem size : 11800 * D11800 < p ∧ 11800 * D11800 < q := by decide +kernel

theorem reach : 2^16970 ≤ X ∧ X < 2^16971 := by decide +kernel

/-- Direct size test for every cofactor subset on both sides. -/
theorem tail {M : ℕ} (lo : 2^16970 ≤ M) (hi : M ≤ X) : FiniteBand.Good M := by
  have lower : max (5396 * p) (5395 * q) ≤ 2^16970 := by decide +kernel
  have upper : 10 * X ≤ 27 * min (5396 * p) (5395 * q) := by decide +kernel
  have cp : X < p * (11800 + 1) := by decide +kernel
  have cq : X < q * (11800 + 1) := by decide +kernel
  exact FiniteBand.goodXY (c := 5396) (b := 5395) cap11800 terminalP terminalQ
    size.1 size.2 (Or.inr adjacent) (lower.trans lo)
    ((Nat.mul_le_mul_left 10 hi).trans upper) (hi.trans_lt cp) (hi.trans_lt cq)

#print axioms terminalP
#print axioms terminalQ
#print axioms floors
#print axioms adjacent
#print axioms size
#print axioms reach
#print axioms tail
end Gap287.G23.SLDay27
