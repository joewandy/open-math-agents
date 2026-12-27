import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Factorization

/-!
Clearing short rows by a small common multiple. No prime distribution
estimate is used. At each halving step a single binomial coefficient
accounts for all prime powers above the new endpoint.
-/

open Finset
namespace Gap287.G23.Alternate

/-- A carry in base p gives the one additional factor of p that can
be required on increasing the least common multiple from n−k to n. -/
theorem lcm_dvd_middle {n k : ℕ} (hn : 0 < n) (half : k ≤ n-k) :
    Nat.lcmUpto n ∣ Nat.lcmUpto (n-k) * n.choose k := by
  have kn : k ≤ n := by omega
  have lower : 1 ≤ n-k := by omega
  have nz := Nat.lcmUpto_ne_zero (n-k)
  have nc := Nat.choose_ne_zero kn
  rw [← Nat.factorization_prime_le_iff_dvd (Nat.lcmUpto_ne_zero n) (Nat.mul_ne_zero nz nc)]
  intro p hp
  rw [Nat.factorization_lcmUpto n hp, Nat.factorization_mul nz nc, Finsupp.add_apply,
    Nat.factorization_lcmUpto (n-k) hp]
  let e := Nat.log p n
  have hi : p^e ≤ n := Nat.pow_log_le_self p hn.ne'
  by_cases lo : p^e ≤ n-k
  · exact (Nat.le_log_of_pow_le hp.one_lt lo).trans (Nat.le_add_right ..)
  have he : 1 ≤ e := by
    by_contra! hz
    have zero : e = 0 := by omega
    rw [zero, pow_zero] at lo
    omega
  have prev : e-1 ≤ Nat.log p (n-k) := by
    apply Nat.le_log_of_pow_le hp.one_lt
    have step : p^(e-1)*p ≤ n := by rw [← pow_succ, Nat.sub_add_cancel he]; exact hi
    have twice := Nat.mul_le_mul_left (p^(e-1)) hp.two_le
    omega
  have carry : 1 ≤ (n.choose k).factorization p := by
    rw [Nat.factorization_choose hp kn (Nat.lt_succ_self (Nat.log p n))]
    apply card_pos.mpr
    refine ⟨e, mem_filter.mpr ⟨mem_Ico.mpr ⟨he, Nat.lt_succ_self e⟩, ?_⟩⟩
    have ht := lt_of_not_ge lo
    rw [Nat.mod_eq_of_lt (half.trans_lt ht), Nat.mod_eq_of_lt ht]
    omega
  change e ≤ _
  omega

/-- The middle entry costs at most four to the power of the lower
half, using the half-row sum in the odd case. -/
theorem choose_half_le (n : ℕ) : n.choose (n/2) ≤ 4^(n/2) := by
  by_cases even : 2*(n/2) = n
  · rw [show (4:ℕ) = 2^2 by decide, ← pow_mul, even]
    exact Nat.choose_le_two_pow _ _
  have h := Nat.sum_range_choose_halfway (n/2)
  rw [show 2*(n/2)+1 = n by omega] at h
  rw [← h]
  exact single_le_sum (f := n.choose) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))

/-- Uniform bound for the least common multiple through n. -/
theorem lcm_le_four_pow (n : ℕ) : Nat.lcmUpto n ≤ 4^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ 1
    · interval_cases n <;> simp [Nat.lcmUpto]
    have kn : n/2 ≤ n := by omega
    calc
      Nat.lcmUpto n ≤ Nat.lcmUpto (n-n/2) * n.choose (n/2) :=
        Nat.le_of_dvd (Nat.mul_pos (Nat.lcmUpto_pos _) (Nat.choose_pos kn))
          (lcm_dvd_middle (by omega) (by omega))
      _ ≤ 4^(n-n/2) * 4^(n/2) := Nat.mul_le_mul (ih _ (by omega)) (choose_half_le n)
      _ = 4^n := by rw [← pow_add, Nat.sub_add_cancel kn]

#print axioms lcm_dvd_middle
#print axioms choose_half_le
#print axioms lcm_le_four_pow
end Gap287.G23.Alternate
