import Mathlib

/-! Count the highest prime powers missing from a nearby integer. -/

noncomputable section
namespace Gap287.G23.Tail
open Finset Real
open scoped Classical

variable {N T : ℕ}

def missing (T : ℕ) (y : ℤ) : Finset ℕ :=
  T.primesLE.filter (fun p => ¬ p ^ Nat.log p T ∣ y.natAbs)

theorem missing_prime {p : ℕ} {y : ℤ} (hp : p ∈ missing T y) :
    p.Prime ∧ p ≤ T := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).symm

theorem missing_count (y : ℤ) : #(missing T y) ≤ T := by
  refine le_trans (b := #(range T)) ?_ (by simp)
  exact card_le_card_of_injOn (fun p => p-1)
    (by intro p hp; have h := missing_prime hp; exact mem_range.mpr (by have := h.1.pos; dsimp; omega))
    (by intro p hp q hq e; dsimp only at e; have := (missing_prime hp).1.pos; have := (missing_prime hq).1.pos; omega)

theorem code_multiplier (ht : T ≤ N) (ty : 0 < T) (y : ℤ) :
    ∃ d : ℕ, 0 < d ∧ d ≤ N ^ #(missing T y) ∧ T.lcmUpto ∣ d*y.natAbs := by
  let m := missing T y
  let f := fun p => p ^ Nat.log p T
  refine ⟨∏ p ∈ m, f p, prod_pos (fun p hp => pow_pos (missing_prime hp).1.pos _), ?_, ?_⟩
  · rw [← prod_const]
    exact prod_le_prod' (fun p _ => le_trans (Nat.pow_log_le_self p ty.ne') ht)
  · refine (Nat.dvd_iff_prime_pow_dvd_dvd ..).mpr ?_
    intro p k hp hk
    rw [hp.pow_dvd_iff_le_factorization (Nat.lcmUpto_pos _).ne',
        Nat.factorization_lcmUpto _ hp] at hk
    have le : p^k ∣ f p := pow_dvd_pow _ hk
    by_cases h : f p ∣ y.natAbs
    · exact le.trans (dvd_mul_of_dvd_right h _)
    have hle : p ≤ T := by
      by_contra! ng
      have h0 : Nat.log p T = 0 := by
        by_contra! pos
        exact ng.not_ge (by simpa using Nat.pow_le_of_le_log ty.ne' (show 1 ≤ Nat.log p T by omega))
      exact h (by simp [f,h0])
    have pm : p ∈ m := mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hle,hp⟩,h⟩
    exact le.trans (dvd_mul_of_dvd_left (dvd_prod_of_mem f pm) _)

theorem omega_bound {n : ℕ} (p : 0 < n) (cap : n ≤ N) :
    (#n.primeFactors:ℝ) ≤ 2*log N := by
  have h : 2 ^ #n.primeFactors ≤ N := by
    calc
      _ = ∏ _ ∈ n.primeFactors, 2 := (prod_const _).symm
      _ ≤ ∏ i ∈ n.primeFactors, i := prod_le_prod' (fun i hi => (Nat.prime_of_mem_primeFactors hi).two_le)
      _ ≤ n := Nat.le_of_dvd p (Nat.prod_primeFactors_dvd n)
      _ ≤ N := cap
  have l := log_le_log (by positivity) (show (2:ℝ)^#n.primeFactors ≤ N by exact_mod_cast h)
  rw [log_pow] at l
  nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α:=ℝ) (#n.primeFactors)]

#print axioms missing_prime
#print axioms missing_count
#print axioms code_multiplier
#print axioms omega_bound
end Gap287.G23.Tail
end
