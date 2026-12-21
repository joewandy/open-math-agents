import FormalConjectures.ErdosProblems.«287»

-- Reduction Erdos287.erdos_287.R3 of Erdős Problem 287
-- Credit: @joewandy
/-!
The index M is the largest denominator. The two numerical endpoints
are inclusive. The larger one uses the 145-group parameters from
Galuisss/erdos-287-lean, Erdos287/ClassicalDI/Parameters.lean.
No theorem about that range or the intervening counts is assumed
outside the displayed hypotheses.
-/

namespace OMA.R_Erdos287_erdos_287_R3

open Finset
open scoped Classical

/-- Continuous finite range, including its last maximum. -/
def H1 : Prop :=
  ∀ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ),
    StrictMono s → 1 < s ⟨0, by omega⟩ →
    ∑ i : Fin k, 1 / (s i : ℝ) = 1 →
    s ⟨k-1, by omega⟩ ≤ 2718 * (6 * 2454985271^224) / 1000 →
    3 ≤ Erdos287.max_gap k s

/-- Either strict count forces the gap. The starts in the first
count have two large prime factors, one at each site. In the second
count the second site itself is prime. A possible exception needs a
nonempty set of cofactors passing the cleared numerator test. -/
def H2 : Prop :=
  let Exceptional (M q : ℕ) : Prop :=
    ∃ J : Finset ℕ, J.Nonempty ∧
      (∀ j ∈ J, 13533*(M/q) < 100000*j ∧ j ≤ M/q) ∧
      ∀ D : ℕ, (∀ j ∈ J, j ∣ D) → q ∣ ∑ j ∈ J, D / j
  let Large (M K n : ℕ) : Prop :=
    ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ M < q*(K+1)
  let Possible (M K n : ℕ) : Prop :=
    ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ M < q*(K+1) ∧ Exceptional M q
  let starts (M K : ℕ) : Finset ℕ :=
    (Ico (M/2+1) M).filter (fun n => Large M K n ∧ Large M K (n+1))
  let escapes (M K : ℕ) : Finset ℕ :=
    (starts M K).filter (fun n => Possible M K n ∨ Possible M K (n+1))
  let predecessors (M K : ℕ) : Finset ℕ :=
    (Ico (M/2+1) M).filter (fun n => Large M K n ∧ (n+1).Prime)
  let escapedPredecessors (M K : ℕ) : Finset ℕ :=
    (predecessors M K).filter (fun n => Possible M K n)
  let Enough (M : ℕ) : Prop :=
    ∃ K : ℕ, (escapes M K).card < (starts M K).card ∨
      (escapedPredecessors M K).card < (predecessors M K).card
  ∀ M : ℕ, Enough M →
    ∀ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ),
      StrictMono s → 1 < s ⟨0, by omega⟩ →
      ∑ i : Fin k, 1 / (s i : ℝ) = 1 →
      s ⟨k-1, by omega⟩ = M →
      3 ≤ Erdos287.max_gap k s

/-- Arithmetic question in the intervening interval. Both the count
used and its cofactor limit K may depend on M. -/
def H3 : Prop :=
  let Exceptional (M q : ℕ) : Prop :=
    ∃ J : Finset ℕ, J.Nonempty ∧
      (∀ j ∈ J, 13533*(M/q) < 100000*j ∧ j ≤ M/q) ∧
      ∀ D : ℕ, (∀ j ∈ J, j ∣ D) → q ∣ ∑ j ∈ J, D / j
  let Large (M K n : ℕ) : Prop :=
    ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ M < q*(K+1)
  let Possible (M K n : ℕ) : Prop :=
    ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ M < q*(K+1) ∧ Exceptional M q
  let starts (M K : ℕ) : Finset ℕ :=
    (Ico (M/2+1) M).filter (fun n => Large M K n ∧ Large M K (n+1))
  let escapes (M K : ℕ) : Finset ℕ :=
    (starts M K).filter (fun n => Possible M K n ∨ Possible M K (n+1))
  let predecessors (M K : ℕ) : Finset ℕ :=
    (Ico (M/2+1) M).filter (fun n => Large M K n ∧ (n+1).Prime)
  let escapedPredecessors (M K : ℕ) : Finset ℕ :=
    (predecessors M K).filter (fun n => Possible M K n)
  let Enough (M : ℕ) : Prop :=
    ∃ K : ℕ, (escapes M K).card < (starts M K).card ∨
      (escapedPredecessors M K).card < (predecessors M K).card
  ∀ M : ℕ, 2718 * (6 * 2454985271^224) / 1000 < M →
    M < 2 ^ (2 ^ (4096 * (145 * 2^400000000000)^10)) → Enough M

/-- Large range, starting at the threshold itself. -/
def H4 : Prop :=
  ∀ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ),
    StrictMono s → 1 < s ⟨0, by omega⟩ →
    ∑ i : Fin k, 1 / (s i : ℝ) = 1 →
    2 ^ (2 ^ (4096 * (145 * 2^400000000000)^10)) ≤ s ⟨k-1, by omega⟩ →
    3 ≤ Erdos287.max_gap k s

theorem main : H1 → H2 → H3 → H4 → type_of% @Erdos287.erdos_287 := by
  intro h₁ h₂ h₃ h₄ k hk s hmono hfirst hsum
  let M := s ⟨k-1, by omega⟩
  by_cases lo : M ≤ 2718 * (6 * 2454985271^224) / 1000
  · exact h₁ k hk s hmono hfirst hsum lo
  by_cases hi : 2 ^ (2 ^ (4096 * (145 * 2^400000000000)^10)) ≤ M
  · exact h₄ k hk s hmono hfirst hsum hi
  have h := h₃ M (Nat.lt_of_not_le lo) (Nat.lt_of_not_le hi)
  exact h₂ M h k hk s hmono hfirst hsum rfl

end OMA.R_Erdos287_erdos_287_R3
