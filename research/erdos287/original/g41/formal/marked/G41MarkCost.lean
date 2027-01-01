import G41MarkRange

/-! Multiplicity at one complete modulus. Each coordinate divides this
modulus and the additional local absolute sums cost one more divisor power. -/
noncomputable section
namespace Gap287.G41.Marked
open Finset Rounding Gap287.G41.Polynomial
open scoped Classical
set_option maxHeartbeats 1700000

variable {k q i R v : ℕ} {b : Forms} {u x : ℝ} {r : Option ℕ} {P : Finset ℕ}

def candidates (k q : ℕ) := Fintype.piFinset fun _ : Fin k => q.divisors

theorem divisorCount (qp : 0 < q) : 2^q.primeFactors.card ≤ q.divisors.card := by
  rw [Nat.card_divisors qp.ne',← prod_const]
  apply prod_le_prod (fun _ _ => Nat.zero_le _)
  intro p hp
  rw [← Nat.support_factorization,Finsupp.mem_support_iff] at hp
  omega

theorem supportCost {m n : Fin b.k → ℕ} (qp : 0 < q) (eq : modulus b i m n = q) :
    (2:ℝ)^(support m ∪ support n).card ≤ q.divisors.card := by
  have sub : support m ∪ support n ⊆ q.primeFactors := by
    intro p hp
    have pp : p.Prime := (mem_union.mp hp).elim Nat.prime_of_mem_primeFactors
      Nat.prime_of_mem_primeFactors
    refine Nat.mem_primeFactors.mpr ⟨pp,?_,qp.ne'⟩
    rw [← eq]
    exact dvd_mul_of_dvd_left (dvd_prod_of_mem (fun p => p) hp) _
  have bound := (Nat.pow_le_pow_right (by decide : 0 < 2) (card_le_card sub)).trans
    (divisorCount qp)
  exact_mod_cast bound

theorem countCandidates : (candidates k q).card = q.divisors.card^k := by
  rw [candidates,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin]

theorem member {m : Fin k → ℕ} (sq : Squarefree (∏ j, m j))
    (sub : support m ⊆ P) (qp : 0 < q) (dvd : (∏ p ∈ P, p) ∣ q) : m ∈ candidates k q := by
  have d : (∏ j, m j) ∣ q := by
    have h := prod_dvd_prod_of_subset _ _ (fun p => p) sub
    rw [support,Nat.prod_primeFactors_of_squarefree sq] at h
    exact h.trans dvd
  apply Fintype.mem_piFinset.mpr
  exact fun j => Nat.mem_divisors.mpr ⟨(dvd_prod_of_mem m (mem_univ j)).trans d,qp.ne'⟩

theorem multiplicity (b : Forms) (i : ℕ) (u : ℝ) (R : ℕ) (r : Option ℕ) (qp : 0 < q) :
    (((rows b.k u R none) ×ˢ (rows b.k u R r)).filter
      fun pair => modulus b i pair.1 pair.2 = q).card ≤ q.divisors.card^(2*b.k) := by
  apply le_trans (b := (candidates b.k q ×ˢ candidates b.k q).card)
  · apply card_le_card
    intro pair h
    obtain ⟨m,n⟩ := pair
    obtain ⟨h,eq⟩ := mem_filter.mp h
    obtain ⟨hm,hn⟩ := mem_product.mp h
    have dvd : (∏ p ∈ support m ∪ support n, p) ∣ q := by
      rw [← eq]
      exact dvd_mul_right ..
    exact mem_product.mpr ⟨member (rowSquarefree hm) subset_union_left qp dvd,
      member (rowSquarefree hn) subset_union_right qp dvd⟩
  rw [card_product,countCandidates,← pow_add,two_mul]

theorem totalCost {E : ℕ → ℝ} (dist : Weighted b.k v x E)
    (fits : ∀ m ∈ rows b.k u R none, ∀ n ∈ rows b.k u R r,
      modulus b i m n ∈ moduli v x) :
    (∑ m ∈ rows b.k u R none, ∑ n ∈ rows b.k u R r,
      (2:ℝ)^(support m ∪ support n).card * E (modulus b i m n)) ≤ allowance x := by
  let A := rows b.k u R none
  let B := rows b.k u R r
  let g := fun pair : (Fin b.k → ℕ) × (Fin b.k → ℕ) => modulus b i pair.1 pair.2
  have img : ∀ pair ∈ A ×ˢ B, g pair ∈ moduli v x := fun pair h =>
    fits _ (mem_product.mp h).1 _ (mem_product.mp h).2
  apply le_trans _ dist.2
  rw [← sum_product',← sum_fiberwise_of_maps_to img]
  apply sum_le_sum
  intro q hq
  have qp := (memModuli.mp hq).1.1
  have ep := (dist.1 _ hq).1
  apply (sum_le_card_nsmul _ _ ((q.divisors.card:ℝ)*E q) ?_).trans
  · rw [nsmul_eq_mul]
    have le : (↑(((A ×ˢ B).filter fun pair => g pair=q).card):ℝ) ≤
        (q.divisors.card:ℝ)^(2*b.k) := by
      exact_mod_cast multiplicity b i u R r qp
    apply (mul_le_mul_of_nonneg_right le (by positivity)).trans
    rw [loss,pow_succ,mul_assoc]
  intro pair h
  have eq : modulus b i pair.1 pair.2 = q := (mem_filter.mp h).2
  rw [eq]
  exact mul_le_mul_of_nonneg_right (supportCost qp eq) ep

#print axioms divisorCount
#print axioms supportCost
#print axioms countCandidates
#print axioms member
#print axioms multiplicity
#print axioms totalCost
end Gap287.G41.Marked
