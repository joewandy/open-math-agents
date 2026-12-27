import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Elementary input to a finite prime reciprocal estimate. For each
positive n the sum of (log p)/p through n differs from log n by at
most three. Comparing factorial valuations suffices. -/

noncomputable section
namespace Gap287.G23.Condition.Primes
open Finset Real

def weighted (n : ℕ) : ℝ := ∑ p ∈ n.primesLE, log p / p
def error (n : ℕ) : ℝ := weighted n - log n
def extra (p : ℕ) : ℝ := log p / ((p:ℝ)-1) - log p / p
def potential (x : ℝ) : ℝ := (log x + 2)/x

theorem log_step {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log y - log x ≤ (y-x)/x := by
  rw [← log_div hy.ne' hx.ne']
  exact (log_le_sub_one_of_pos (div_pos hy hx)).trans (le_of_eq (by field_simp))

theorem factorial_bounds {n : ℕ} (hn : 0 < n) :
    (n:ℝ)*(log n-1) ≤ log n.factorial ∧ log n.factorial ≤ (n:ℝ)*log n := by
  constructor
  · induction n,hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      have pos : 0 < (n:ℝ) := by exact_mod_cast hn
      have step := log_step pos (show 0 < (n:ℝ)+1 by positivity)
      have h := (le_div_iff₀ pos).mp step
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,
        log_mul (by positivity) (by exact_mod_cast (Nat.factorial_pos n).ne')]
      linarith
  · rw [← log_pow]
    exact log_le_log (by exact_mod_cast Nat.factorial_pos n) (by exact_mod_cast Nat.factorial_le_pow n)

theorem factorial_sum (n : ℕ) :
    log n.factorial = ∑ p ∈ n.primesLE, (n.factorial.factorization p:ℝ) * log p := by
  have labels : n.factorial.primeFactors = n.primesLE := by
    ext p
    rw [Nat.mem_primeFactors,Nat.mem_primesLE]
    exact ⟨fun ⟨hp,hd,_⟩ => ⟨hp.dvd_factorial.mp hd,hp⟩,
      fun ⟨hl,hp⟩ => ⟨hp,hp.dvd_factorial.mpr hl,Nat.factorial_ne_zero _⟩⟩
  rw [log_nat_eq_sum_factorization,Finsupp.sum,Nat.support_factorization,labels]

theorem valuation {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (n:ℝ)/p - 1 ≤ n.factorial.factorization p ∧
      (n.factorial.factorization p:ℝ) ≤ n/((p:ℝ)-1) := by
  have pos : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have h : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  constructor
  · have lower : n / p ≤ n.factorial.factorization p := by
      rw [Nat.factorization_factorial hp (show Nat.log p n < Nat.log p n+2 by omega)]
      exact le_trans (by simp : n / p ≤ n / p^1)
        (single_le_sum (fun i _ => Nat.zero_le (n/p^i)) (mem_Ico.mpr ⟨le_rfl,by omega⟩))
    have hle : (n:ℝ) < (p:ℝ)*((n/p:ℕ)+ (1:ℝ)) := by exact_mod_cast Nat.lt_mul_div_succ n hp.pos
    have cast : ((n/p:ℕ):ℝ) ≤ n.factorial.factorization p := by exact_mod_cast lower
    rw [sub_le_iff_le_add,div_le_iff₀ pos]
    nlinarith
  · rw [le_div_iff₀ (sub_pos.mpr h),← Nat.cast_one (R := ℝ),
      ← Nat.cast_sub hp.pos]
    exact_mod_cast (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hp.one_lt)).mp
      (Nat.factorization_factorial_le_div_pred hp n)

private theorem potential_step {x : ℝ} (hx : 1 ≤ x) :
    log (x+1) / x - log (x+1)/(x+1) ≤ potential x-potential (x+1) := by
  have hp : 0 < x := by linarith
  have rise := log_step hp (show 0 < x+1 by positivity)
  have le : (log (x+1)-log x)*(x+1) ≤ 2 := by
    apply le_trans (mul_le_mul_of_nonneg_right rise (by positivity))
    field_simp
    linarith
  unfold potential
  field_simp
  linarith

theorem extra_bound {n : ℕ} (hn : 0 < n) : ∑ p ∈ n.primesLE, extra p ≤ 2 := by
  suffices h : ∑ p ∈ n.primesLE, extra p + potential n ≤ 2 from
    le_trans (le_add_of_nonneg_right (by
      unfold potential
      exact div_nonneg (add_nonneg (log_natCast_nonneg n) (by norm_num)) (Nat.cast_nonneg _))) h
  induction n,hn using Nat.le_induction with
  | base => norm_num [Nat.primesLE_one,potential]
  | succ n hn ih =>
    have e : extra (n+1) ≤ potential n-potential (n+1) := by
      simp only [extra,Nat.cast_succ,add_sub_cancel_right]
      exact potential_step (by exact_mod_cast hn)
    rw [Nat.primesLE_succ]
    split
    · rw [sum_insert (Nat.notMem_primesLE n),Nat.cast_succ]
      linarith
    · have nn : 0 ≤ extra (n+1) := by
        unfold extra
        simp only [Nat.cast_succ,add_sub_cancel_right]
        exact sub_nonneg.mpr (div_le_div_of_nonneg_left (log_nonneg (by simp))
          (by exact_mod_cast hn) (by linarith))
      rw [Nat.cast_succ]
      linarith

theorem bounds {n : ℕ} (hn : 0 < n) : -3 ≤ error n ∧ error n ≤ 3 := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  obtain ⟨flo,fhi⟩ := factorial_bounds hn
  unfold error
  constructor
  · have bound : log n.factorial ≤ (n:ℝ)*(weighted n + ∑ p ∈ n.primesLE, extra p) := by
      rw [factorial_sum,weighted,← sum_add_distrib,mul_sum]
      apply sum_le_sum
      intro p h
      have hv := (valuation (Nat.mem_primesLE.mp h).2 n).2
      rw [extra,add_sub_cancel]
      exact (mul_le_mul_of_nonneg_right hv (log_natCast_nonneg p)).trans (by
        rw [div_mul_eq_mul_div,mul_div_assoc])
    have top := mul_le_mul_of_nonneg_left (extra_bound hn) hp.le
    apply le_of_mul_le_mul_left _ hp
    linarith
  · have bound : (n:ℝ)*weighted n - Chebyshev.theta n ≤ log n.factorial := by
      rw [factorial_sum,Chebyshev.theta_eq_sum_primesLE_log,weighted,mul_sum,
        ← sum_sub_distrib]
      apply sum_le_sum
      intro p h
      have hv := (valuation (Nat.mem_primesLE.mp h).2 n).1
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hv (log_natCast_nonneg p))
      rw [sub_mul,one_mul,div_mul_eq_mul_div,mul_div_assoc]
    have top : Chebyshev.theta n ≤ 3*(n:ℝ) := by
      exact (Chebyshev.theta_le_log4_mul_x hp.le).trans
        (mul_le_mul_of_nonneg_right ((log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)).trans
          (by norm_num)) hp.le)
    apply le_of_mul_le_mul_left _ hp
    linarith

#print axioms factorial_bounds
#print axioms factorial_sum
#print axioms valuation
#print axioms extra_bound
#print axioms bounds
end Gap287.G23.Condition.Primes
