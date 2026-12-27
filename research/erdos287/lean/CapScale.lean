import RenewCap

/-!
A common denominator for every positive cofactor limit. The bound follows
from a single carry in each newly reached prime-power level and the
elementary upper bound on a binomial coefficient.
-/

open Finset

namespace Gap287.G23.CapScale

/-- Each prime power newly reached between m and m+k forces a carry
in base p when adding m and k. -/
private theorem carry {p m k : ℕ} (hp : p.Prime) (positive : 1 ≤ m) (half : k ≤ m)
    (jump : p.log m < p.log (m + k)) : 1 ≤ ((m + k).choose k).factorization p := by
  let j := p.log (m + k)
  have small : m < p ^ j := Nat.lt_pow_of_log_lt hp.one_lt jump
  have large : p ^ j ≤ m + k := Nat.pow_log_le_self p (by omega)
  rw [Nat.factorization_choose' hp (Nat.lt_succ_self _)]
  refine card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_Ico.mpr ⟨?_, Nat.lt_succ_self _⟩, ?_⟩⟩
  · exact Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) jump)
  · rw [Nat.mod_eq_of_lt (half.trans_lt small), Nat.mod_eq_of_lt small, add_comm k]
    exact large

/-- The larger least common multiple divides the smaller one times
a binomial coefficient. The two halves need not have equal sizes. -/
theorem step (m k : ℕ) (positive : 1 ≤ m) (half : k ≤ m) :
    Nat.lcmUpto (m + k) ∣ Nat.lcmUpto m * (m + k).choose k := by
  have cn : (m + k).choose k ≠ 0 := Nat.choose_ne_zero (by omega)
  apply (Nat.factorization_prime_le_iff_dvd (Nat.lcmUpto_ne_zero _)
    (mul_ne_zero (Nat.lcmUpto_ne_zero _) cn)).mp
  intro p hp
  rw [Nat.factorization_mul (Nat.lcmUpto_ne_zero _) cn, Finsupp.add_apply,
    Nat.factorization_lcmUpto _ hp, Nat.factorization_lcmUpto _ hp]
  by_cases old : p.log (m + k) ≤ p.log m
  · exact old.trans (Nat.le_add_right _ _)
  have range : m + k ≤ m * p := by
    have := Nat.mul_le_mul_left m hp.two_le
    omega
  have one : p.log (m + k) ≤ p.log m + 1 :=
    (Nat.log_mono_right range).trans_eq (Nat.log_mul_base hp.one_lt (by omega))
  exact one.trans (Nat.add_le_add_left (carry hp positive half (by omega)) _)

/-- The elementary estimate D ≤ 4^(K-1) for K ≥ 1. -/
theorem lcm_upper (K : ℕ) (hk : 1 ≤ K) : Nat.lcmUpto K ≤ 2 ^ (2 * (K - 1)) := by
  induction K using Nat.strong_induction_on with
  | h K ih =>
    by_cases small : K = 1
    · subst K
      simp [Nat.lcmUpto]
    let m := (K + 1) / 2
    let k := K / 2
    have eq : m + k = K := by omega
    have hm : 1 ≤ m := by omega
    have dvd := step m k hm (by omega)
    rw [eq] at dvd
    have mid : K.choose k ≤ 2 ^ (K - 1) := by
      obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
      exact Nat.choose_succ_le_two_pow l k
    calc
      _ ≤ Nat.lcmUpto m * K.choose k :=
        Nat.le_of_dvd (Nat.mul_pos (Nat.lcmUpto_pos _) (Nat.choose_pos (by omega))) dvd
      _ ≤ 2 ^ (2 * (m - 1)) * 2 ^ (K - 1) := Nat.mul_le_mul (ih m (by omega) hm) mid
      _ ≤ 2 ^ (2 * (K - 1)) := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)

theorem lcm_product (K : ℕ) (hk : 1 ≤ K) :
    K * Nat.lcmUpto K < 2 ^ (3 * K - 2) := by
  have h := Nat.mul_lt_mul_of_lt_of_le (Nat.lt_two_pow_self (n := K)) (lcm_upper K hk)
    (Nat.pow_pos (by decide))
  rwa [← pow_add, show K + 2 * (K - 1) = 3 * K - 2 by omega] at h

theorem valid (K : ℕ) : RenewRow.Cap K (Nat.lcmUpto K) := by
  refine ⟨Nat.lcmUpto_pos _, fun j lo hi => ?_⟩
  exact Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨lo, hi⟩)

/-- A common multiple exists with a uniform three-bits-per-index bound. -/
theorem uniform (K : ℕ) (hk : 1 ≤ K) :
    ∃ D : ℕ, RenewRow.Cap K D ∧ K * D < 2 ^ (3 * K) :=
  ⟨Nat.lcmUpto K, valid K, (lcm_product K hk).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))⟩

#print axioms carry
#print axioms step
#print axioms lcm_upper
#print axioms lcm_product
#print axioms valid
#print axioms uniform

end Gap287.G23.CapScale
