import G41DoubleCountCode
import G41MarkHeight
import G41MarkCost

/-! A uniform natural multiplicity for ordered products and auxiliary
root labels. Only the product needs a divisor-count cutoff. -/
noncomputable section
namespace Gap287.G41.Double
open Finset Real
open scoped Classical
set_option maxHeartbeats 1800000

namespace LabelCount

variable {A I : Type*} {T : Finset A} {f : A → ℕ} {slots : Finset I} {k : ℕ} {v : ℝ}

/-- Use this same natural number for the inner and outer ranks. -/
def m (v : ℝ) := ⌊exp (v^(0.032:ℝ))⌋₊

theorem m_pos (h : Marked.Height k v) : 0 < m v := by
  have vp := zero_lt_one.trans_le h.vp
  exact Nat.floor_pos.mpr (one_le_exp (rpow_pos_of_pos vp _).le)

theorem m_le (v : ℝ) : (m v:ℝ) ≤ exp (v^(0.032:ℝ)) :=
  Nat.floor_le (exp_pos _).le

theorem allowance (h : Marked.Height k v) : (m v:ℝ) ≤ exp (v^(0.037:ℝ)) :=
  (m_le _).trans (exp_le_exp.mpr (rpow_le_rpow_of_exponent_le h.vp (by norm_num)))

theorem room (h : Marked.Height k v) : 10^18+5 ≤ v^(0.0005:ℝ) := by
  have vp := zero_lt_one.trans_le h.vp
  apply le_trans (by norm_num : (10:ℝ)^18+5 ≤ 10^19)
  rw [← log_le_log_iff (by norm_num) (rpow_pos_of_pos vp _), log_pow,log_rpow vp]
  push_cast
  nlinarith only [h.guard,h.kp,log_le_self (by norm_num : (0:ℝ) ≤ 10)]

theorem rootCost (h : Marked.Height k v) : (k:ℝ)+1 ≤ exp (v^(0.0005:ℝ)) := by
  have vp := zero_lt_one.trans_le h.vp
  have a := log_le_self (rpow_pos_of_pos vp (0.0005:ℝ)).le
  rw [log_rpow vp] at a
  rw [← log_le_log_iff (by positivity) (exp_pos _),log_exp]
  exact (log_le_self (by positivity)).trans (by nlinarith only [a,h.guard,h.kp])

theorem price {t r d : ℕ} (h : Marked.Height k v)
    (count : r ≤ 10^18+3) (tau : (t:ℝ) ≤ exp (v^(0.031:ℝ)))
    (primes : (d:ℝ) ≤ 2*v^(0.031:ℝ)) :
    t^r * (k+1)^d ≤ m v := by
  have vp := zero_lt_one.trans_le h.vp
  have u : (r:ℝ) ≤ 10^18+3 := by exact_mod_cast count
  have z : (k+1:ℝ) ≤ exp (v^(0.0005:ℝ)) := rootCost h
  apply Nat.le_floor
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  apply (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) tau r)
    (pow_le_pow_left₀ (by positivity) z d) (by positivity) (by positivity)).trans
  rw [← exp_nat_mul,← exp_nat_mul,← exp_add,exp_le_exp]
  have a := mul_le_mul_of_nonneg_right u (rpow_pos_of_pos vp (0.0315:ℝ)).le
  have b := mul_le_mul_of_nonneg_right primes (rpow_pos_of_pos vp (0.0005:ℝ)).le
  rw [mul_assoc,← rpow_add vp,show (0.031:ℝ)+0.0005 = 0.0315 by norm_num] at b
  have c := mul_le_mul_of_nonneg_right (room h) (rpow_pos_of_pos vp (0.0315:ℝ)).le
  rw [← rpow_add vp,show (0.0005:ℝ)+0.0315 = 0.032 by norm_num] at c
  have e := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le h.vp
    (by norm_num : (0.031:ℝ) ≤ 0.0315)) (Nat.cast_nonneg (α:=ℝ) r)
  linarith only [a,b,c,e]

theorem primeCount {n : ℕ} (np : 0 < n)
    (tau : (n.divisors.card:ℝ) ≤ exp (v^(0.031:ℝ))) :
    (n.primeFactors.card:ℝ) ≤ 2*v^(0.031:ℝ) := by
  have le : (2:ℝ)^n.primeFactors.card ≤ n.divisors.card := by
    exact_mod_cast Marked.divisorCount np
  have b := log_le_log (by positivity) (le.trans tau)
  rw [log_pow,log_exp] at b
  have a := mul_le_mul_of_nonneg_left log_two_gt_d9.le
    (Nat.cast_nonneg (α:=ℝ) n.primeFactors.card)
  linarith only [a,b,Nat.cast_nonneg (α:=ℝ) n.primeFactors.card]

namespace Code
variable (c : Code T f slots k)
include c

theorem ofBounds (h : Marked.Height k v) (count : slots.card ≤ 10^18+3)
    (tau : ∀ x ∈ T, ((f x).divisors.card:ℝ) ≤ exp (v^(0.031:ℝ)))
    (primes : ∀ x ∈ T, ((f x).primeFactors.card:ℝ) ≤ 2*v^(0.031:ℝ)) :
    Multiplicity T f (m v) := by
  intro n
  by_cases b : (T.filter (fun x => f x = n)).Nonempty
  · obtain ⟨x,hx⟩ := b
    obtain ⟨hx₀,e⟩ := mem_filter.mp hx
    rw [← e]
    exact (c.card _).trans (price h count (tau x hx₀) (primes x hx₀))
  rw [not_nonempty_iff_eq_empty.mp b,card_empty]
  exact Nat.zero_le _

theorem bound (h : Marked.Height k v) (count : slots.card ≤ 10^18+3)
    (tau : ∀ x ∈ T, ((f x).divisors.card:ℝ) ≤ exp (v^(0.031:ℝ)))
    (primes : ∀ x ∈ T, ((f x).primeFactors.card:ℝ) ≤ 2*v^(0.03:ℝ)) :
    Multiplicity T f (m v) :=
  c.ofBounds h count tau fun x hx => (primes x hx).trans
    (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le h.vp (by norm_num)) (by norm_num))

theorem boundOfTau (h : Marked.Height k v) (count : slots.card ≤ 10^18+3)
    (tau : ∀ x ∈ T, ((f x).divisors.card:ℝ) ≤ exp (v^(0.031:ℝ))) :
    Multiplicity T f (m v) :=
  c.ofBounds h count tau fun x hx => primeCount (c.pos x hx) (tau x hx)

#print axioms bound
#print axioms boundOfTau
end Code

#print axioms m_pos
#print axioms m_le
#print axioms allowance
end LabelCount
end Gap287.G41.Double
