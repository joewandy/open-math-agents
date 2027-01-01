import G41RoundLocal

/-! Re-index each untested polynomial by distinct prime divisors.
Missing coordinates contribute a factor one on the enlarged support. -/
noncomputable section
namespace Gap287.G41.Rounding
open Finset Gap287.G41.Polynomial
open scoped Classical
set_option maxHeartbeats 1350000

variable {k R p : ℕ} {V : ℝ} {l r : Option ℕ} {m n : Fin k → ℕ}

def actual (T : ℕ → ℕ → ℕ) (p : ℕ) (a : Option (Fin k)) (x : ℕ) : ℝ :=
  match a with
  | none => 1
  | some i => factor T x i.val p ∅

def term (T : ℕ → ℕ → ℕ) (m : Fin k → ℕ) (x : ℕ) :=
  ∏ p ∈ support m, actual T p (owner m p) x

def pairTerm (T : ℕ → ℕ → ℕ) (m n : Fin k → ℕ) (p x : ℕ) :=
  actual T p (owner m p) x * actual T p (owner n p) x

theorem actualValue {T : ℕ → ℕ → ℕ} {u : Fin k → ℕ}
    (roots : ∀ i : Fin k, ∀ x, p ∣ T i.val x ↔ x % p = u i)
    (a : Option (Fin k)) (x : ℕ) : actual T p a x = value u p a (x%p) := by
  cases a with
  | none => rfl
  | some i => simp [actual,value,factor,roots i]

theorem coverage (hm : Squarefree (∏ i, m i)) (hn : Squarefree (∏ i, n i))
    (hp : p ∈ support m ∪ support n) :
    owner m p ≠ none ∨ owner n p ≠ none := by
  rcases mem_union.mp hp with left|right
  · exact Or.inl fun e => ((owner_none hm (Nat.prime_of_mem_primeFactors left)).mp e) left
  exact Or.inr fun e => ((owner_none hn (Nat.prime_of_mem_primeFactors right)).mp e) right

theorem factored (T : ℕ → ℕ → ℕ) (x : ℕ) (hm : Squarefree (∏ i, m i)) :
    (∏ i : Fin k, ∏ p ∈ (m i).primeFactors, factor T x i.val p ∅) = term T m x := by
  rw [term,support_eq hm,prod_biUnion (support_split hm)]
  apply prod_congr rfl
  intro i _
  apply prod_congr rfl
  intro p hp
  rw [(owner_iff hm (Nat.prime_of_mem_primeFactors hp)).mpr (Nat.dvd_of_mem_primeFactors hp)]
  rfl

theorem polySum (k : ℕ) (V : ℝ) (R : ℕ) (T : ℕ → ℕ → ℕ) (l : Option ℕ) (x : ℕ) :
    poly k V R T l ∅ x =
      ∑ m ∈ rows k V R l, rowWeight V l m * term T m x := by
  apply sum_congr rfl
  intro m hm
  rw [prod_mul_distrib,rowWeight,factored T x (rowSquarefree hm)]

theorem combine (T : ℕ → ℕ → ℕ) (x : ℕ) (hm : Squarefree (∏ i, m i))
    (hn : Squarefree (∏ i, n i)) :
    term T m x * term T n x = ∏ p ∈ support m ∪ support n, pairTerm T m n p x := by
  unfold pairTerm term
  rw [prod_mul_distrib]
  congr 1
  · apply prod_subset subset_union_left
    intro p hp miss
    have pp := Nat.prime_of_mem_primeFactors ((mem_union.mp hp).resolve_left miss)
    rw [(owner_none hm pp).mpr miss]
    rfl
  apply prod_subset subset_union_right
  intro p hp miss
  have pp := Nat.prime_of_mem_primeFactors ((mem_union.mp hp).resolve_right miss)
  rw [(owner_none hn pp).mpr miss]
  rfl

theorem expand (s : Finset ℕ) (k : ℕ) (V : ℝ) (R : ℕ) (T : ℕ → ℕ → ℕ) (l r : Option ℕ) :
    ∑ x ∈ s, poly k V R T l ∅ x * poly k V R T r ∅ x =
      ∑ m ∈ rows k V R l, ∑ n ∈ rows k V R r,
        rowWeight V l m * rowWeight V r n * ∑ x ∈ s, term T m x * term T n x := by
  simp only [polySum,sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  apply sum_congr rfl
  intro x _
  ring

#print axioms actualValue
#print axioms coverage
#print axioms factored
#print axioms polySum
#print axioms combine
#print axioms expand
end Gap287.G41.Rounding
