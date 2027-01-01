import G41Sieve
import Mathlib.Analysis.Complex.ExponentialBounds

/-! A positive lower bound at the spacing scale used in the eleven-group construction. -/
namespace Gap287.G41.Sieve
open Finset Real
open scoped Classical
set_option maxHeartbeats 1200000
variable {F : ℕ → Finset ℕ} {P : Finset ℕ} {k : ℕ}

theorem density (v : Valid P F k) (large : ∀ p ∈ P, 2*k ≤ p)
    (small : ∑ p ∈ P, frac F p ≤ 9*k) :
    1 ≤ (2:ℝ)^(30*k) * ∏ p ∈ P, (1 - frac F p) := by
  have halved (p : ℕ) (hp : p ∈ P) : frac F p ≤ 1/2 := by
    unfold frac
    rw [div_le_iff₀ (by exact_mod_cast (v p hp).1.pos)]
    have bound : (2:ℝ) * (F p).card ≤ p := by
      exact_mod_cast (Nat.mul_le_mul_left 2 (v p hp).2.2).trans (large p hp)
    linarith
  have pos (p : ℕ) (hp : p ∈ P) : 0 < 1 - frac F p := by linarith [halved p hp]
  have localLog (p : ℕ) (hp : p ∈ P) : -2 * frac F p ≤ log (1-frac F p) := by
    have e := log_le_sub_one_of_pos (inv_pos.mpr (pos p hp))
    rw [log_inv] at e
    have z : (1 - frac F p)⁻¹ ≤ 1 + 2*frac F p := by
      rw [inv_le_iff_one_le_mul₀ (pos p hp)]
      nlinarith only [halved p hp,(fracRange v hp).1]
    linarith only [e, z]
  have bound := sum_le_sum (s := P) localLog
  rw [← mul_sum] at bound
  have pp := prod_pos pos
  rw [← log_le_log_iff (by norm_num) (by positivity), log_one,
    log_mul (by positivity) pp.ne',log_pow,log_prod (fun p hp => (pos p hp).ne')]
  push_cast
  linarith only [bound,small,mul_le_mul_of_nonneg_left log_two_gt_d9.le
    (Nat.cast_nonneg (α := ℝ) k), Nat.cast_nonneg (α := ℝ) k]

theorem tail {x : ℝ} (nn : 0 ≤ x) (small : x ≤ 9*k) :
    (2:ℝ)^(60*k) * loss x (60*k) ≤ 1 := by
  have h : exp (4*x) ≤ (2:ℝ)^(60*k) := by
    rw [← log_le_log_iff (exp_pos _) (by positivity), log_exp, log_pow]
    push_cast
    linarith only [small, mul_le_mul_of_nonneg_left log_two_gt_d9.le
      (Nat.cast_nonneg (α := ℝ) k),Nat.cast_nonneg (α := ℝ) k]
  have upper := (pow_div_factorial_le_exp (4*x) (by positivity) (60*k)).trans h
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^(60*k))
  unfold loss
  rw [← mul_assoc, ← mul_pow, ← mul_div_assoc, ← mul_pow, mul_one]
  norm_num at upper ⊢
  exact upper

theorem cost (hk : 2 ≤ k) (size : P.card < k^6) :
    (2:ℝ)^(60*k) * branches k P (60*k) ≤ (k:ℝ)^(850*k) := by
  have hp : 0 < k := by omega
  have head : 1 + k*P.card ≤ k^7 := by
    have d := Nat.mul_le_mul_left k size
    rw [Nat.mul_succ,← pow_succ',show 6+1=7 by decide] at d
    omega
  have h : (2:ℕ)^(60*k)*(1+k*P.card)^(60*k) ≤ k^(850*k) := by
    rw [← mul_pow]
    apply le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul hk head) _)
    rw [← pow_succ', ← pow_mul]
    exact Nat.pow_le_pow_right hp (by omega)
  unfold branches
  exact_mod_cast h

theorem supply (hk : 2 ≤ k) (size : P.card < k^6) (v : Valid P F k)
    (large : ∀ p ∈ P, 2*k ≤ p) (recip : ∑ p ∈ P, 1/(p:ℝ) ≤ 9) :
    ∃ n < k^(850*k), ∀ p ∈ P, n % p ∉ F p := by
  have small : ∑ p ∈ P, frac F p ≤ 9*k := by
    apply le_trans _ (mul_le_mul_of_nonneg_right recip (Nat.cast_nonneg (α := ℝ) k))
    rw [sum_mul]
    apply sum_le_sum
    intro p hp
    rw [div_mul_eq_mul_div,one_mul]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (v p hp).2.2) (by positivity)
  let H := k^(850*k)
  have h := bound (A := ∅) (by intro p hp; simp at hp) v (by simp) H (60*k)
  simp only [error,expected,prod_empty,mul_one,one_mul] at h
  have pr := density v large small
  have main := mul_le_mul_of_nonneg_left pr (by positivity : (0:ℝ) ≤ 2^(30*k))
  rw [mul_one,← mul_assoc, ← pow_add,show 30*k+30*k = 60*k by omega] at main
  have strong : (2:ℝ) < 2^(30*k) := by
    exact (by norm_num : (2:ℝ) < 2^(2:ℕ)).trans_le
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have lk := tail (show 0 ≤ ∑ p ∈ P, frac F p from sum_nonneg fun p hp => (fracRange v hp).1) small
  have C : 0 < (H:ℝ) := by unfold H; positivity
  have co : (2:ℝ)^(60*k) * branches k P (60*k) ≤ H := by
    unfold H
    rw [Nat.cast_pow]
    exact cost hk size
  have positive : 0 < (allowed H F ∅ P).card := by
    by_contra! neg
    have zero := Nat.eq_zero_of_le_zero neg
    rw [zero,Nat.cast_zero] at h
    have contradiction := mul_le_mul_of_nonneg_left (abs_le.mp h).1
      (show (0:ℝ) ≤ 2^(60*k) by positivity)
    linarith only [contradiction,co,mul_lt_mul_of_pos_left (strong.trans_le main) C,
      mul_le_mul_of_nonneg_left lk C.le]
  obtain ⟨n,hn⟩ := card_pos.mp positive
  exact ⟨n,mem_range.mp (mem_filter.mp hn).1,(mem_filter.mp hn).2.2⟩

#print axioms density
#print axioms tail
#print axioms cost
#print axioms supply
end Gap287.G41.Sieve
