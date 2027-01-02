import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! A uniform divisor allowance on the unbounded Fourier annuli. -/
noncomputable section
namespace Gap287.G41.Divisors
open Finset Real
set_option maxHeartbeats 1800000

/-- Below the prime split use division with remainder, so the cost is
independent of the (possibly very large) exponent. -/
theorem localBound (p j m : ℕ) (hp : 2 ≤ p) (hm : 0 < m) :
    (j+1)^m ≤ (if p < 2^m then m^m else 1) * p^j := by
  split
  · have h : j + 1 ≤ m * (2^(j/m)) := by
      apply le_trans _ (Nat.mul_le_mul_left m (show j/m+1 ≤ 2^(j/m) from Nat.lt_two_pow_self))
      rw [Nat.mul_add,Nat.mul_one]
      have := Nat.mod_add_div j m
      have := Nat.mod_lt j hm
      omega
    apply le_trans (Nat.pow_le_pow_left h m)
    rw [mul_pow,← pow_mul,Nat.mul_comm (j/m)]
    have hq := Nat.mul_div_le j m
    gcongr
    omega
  · rename_i h
    rw [one_mul]
    apply le_trans (Nat.pow_le_pow_left (show j+1 ≤ 2^j from Nat.lt_two_pow_self) m)
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    exact Nat.pow_le_pow_left (le_of_not_gt h) j

theorem globalBound {n m : ℕ} (hm : 0 < m) :
    n.divisors.card^m ≤ (m^m)^(2^m) * n := by
  by_cases hn : n = 0
  · simp [hn,hm.ne']
  rw [Nat.card_divisors hn,← prod_pow]
  calc
    _ ≤ ∏ p ∈ n.primeFactors,
        (if p < 2^m then m^m else 1) * p^(n.factorization p) := by
      exact prod_le_prod' (fun p hp => localBound p _ _ (Nat.prime_of_mem_primeFactors hp).two_le hm)
    _ ≤ _ := by
      rw [prod_mul_distrib,← prod_filter,prod_const]
      have hp : ∏ p ∈ n.primeFactors, p^(n.factorization p) = n :=
        Nat.prod_factorization_pow_eq_self hn
      rw [hp]
      have hcard : (n.primeFactors.filter (· < 2^m)).card ≤ 2^m := by
        apply le_trans (b := (range (2^m)).card) (card_le_card _)
        · rw [card_range]
        · intro p hp'
          exact mem_range.mpr (mem_filter.mp hp').2
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by positivity) hcard)

theorem allowance (m : ℕ) :
    (m^m)^(2^m) ≤ 2^(2^(3*m)) := by
  have hp : m ≤ 2^m := (Nat.lt_two_pow_self (n := m)).le
  calc
    _ ≤ ((2^m)^m)^(2^m) := Nat.pow_le_pow_left (Nat.pow_le_pow_left hp _) _
    _ = 2^(m*m*2^m) := by rw [pow_mul,pow_mul]
    _ ≤ 2^(2^m*2^m*2^m) := by gcongr; norm_num
    _ = _ := by rw [← pow_add,← pow_add,show m+m+m = 3*m by omega]

theorem fourier {n k : ℕ} {x L : ℝ}
    (kbig : 10^60 ≤ k) (start : (2:ℝ)^(2^(3*k^2) : ℕ) ≤ x)
    (hl : 1 ≤ L) (size : (n:ℝ) ≤ x^(10*k)*L^2) :
    (n.divisors.card:ℝ) ≤ x^(1/10^55 : ℝ) * L^(1/32:ℝ) := by
  have kp : 0 < k := by omega
  have xp : 1 ≤ x := le_trans (one_le_pow₀ (by norm_num)) start
  have x0 := zero_lt_one.trans_le xp
  have l0 := zero_lt_one.trans_le hl
  have hpp : 0 < k^2 := by positivity
  have hnum : ((10*k+1:ℕ):ℝ) ≤ (1/10^55:ℝ) * ((k^2:ℕ):ℝ) := by
    push_cast
    have h : (10:ℝ)^60 ≤ k := by exact_mod_cast kbig
    nlinarith only [h,mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) k)]
  have hden : (2:ℝ) ≤ (1/32:ℝ)*((k^2:ℕ):ℝ) := by
    push_cast
    have hp : (8:ℝ) ≤ k := by exact_mod_cast (show 8 ≤ k by omega)
    nlinarith
  have big : ((((k^2)^(k^2))^(2^(k^2)) : ℕ):ℝ) ≤ x := by
    apply le_trans _ start
    exact_mod_cast allowance (k^2)
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hpp.ne').mp
  calc
    _ ≤ ((((k^2)^(k^2))^(2^(k^2)) : ℕ):ℝ) * (n:ℝ) := by
      exact_mod_cast (globalBound (n := n) (m := k^2) hpp)
    _ ≤ x * (x^(10*k)*L^2) := by gcongr
    _ = x^(10*k+1)*L^2 := by rw [pow_succ];ring
    _ ≤ _ := by
      rw [mul_pow,← rpow_mul_natCast x0.le,← rpow_mul_natCast l0.le]
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le xp hnum
      · rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le hl hden

/-- One integer budget works on the whole annulus, including b/Δ and
all the signed residuals. The use of the floor spends no extra factor. -/
def cap (x L : ℝ) := ⌊x^(1/10^55 : ℝ) * L^(1/32:ℝ)⌋₊

theorem index {n k : ℕ} {x L : ℝ}
    (kbig : 10^60 ≤ k) (start : (2:ℝ)^(2^(3*k^2) : ℕ) ≤ x)
    (hl : 1 ≤ L) (size : (n:ℝ) ≤ x^(10*k)*L^2) :
    n.divisors.card ≤ cap x L := Nat.le_floor (fourier kbig start hl size)

theorem power {n k : ℕ} {x : ℝ}
    (kbig : 10^60 ≤ k) (start : (2:ℝ)^(2^(3*k^2) : ℕ) ≤ x)
    (size : (n:ℝ) ≤ x^(10*k)) :
    (n.divisors.card:ℝ)^(10^22:ℕ) ≤ x^(1/10^30 : ℝ) := by
  have xp : 1 ≤ x := le_trans (one_le_pow₀ (by norm_num)) start
  have h := fourier (n := n) (L := 1) kbig start le_rfl (by simpa using size)
  rw [Real.one_rpow,mul_one] at h
  apply le_trans (pow_le_pow_left₀ (by positivity) h _)
  rw [← Real.rpow_mul_natCast (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le xp (by norm_num)

#print axioms localBound
#print axioms globalBound
#print axioms allowance
#print axioms fourier
#print axioms index
#print axioms power
end Gap287.G41.Divisors
