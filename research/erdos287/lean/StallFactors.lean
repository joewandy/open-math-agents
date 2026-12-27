import Mathlib

/-! Each strictly larger number congruent to n modulo n² has an
additional prime factor. This counts distinct primes. -/
namespace Gap287.G23.Stall
open Finset

theorem fresh_factor {n m : ℕ} (pos : 0 < n) (inc : n < m) (same : n ≡ m [MOD n^2]) :
    ∃ r : ℕ, r.Prime ∧ r ∣ m ∧ ¬ r ∣ n := by
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' inc.le).mp same
  have nz : k ≠ 0 := by
    intro zero
    rw [zero,mul_zero] at hk
    omega
  have eq : m = n * (1 + k*n) := by
    calc
      m = n + (m-n) := by omega
      _ = n * (1+k*n) := by rw [hk]; ring
  have gt : 1 < 1+k*n := by
    have := Nat.mul_pos (Nat.pos_of_ne_zero nz) pos
    omega
  obtain ⟨r,prime,dv⟩ := Nat.exists_prime_and_dvd gt.ne'
  refine ⟨r,prime,eq.symm ▸ dvd_mul_of_dvd_right dv n,fun bad => ?_⟩
  exact prime.not_dvd_one ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_right bad k)).mpr dv)

theorem factor_growth {n m : ℕ} (pos : 0 < n) (inc : n < m) (same : n ≡ m [MOD n^2]) :
    n.primeFactors ⊂ m.primeFactors := by
  have d : n ∣ n^2 := dvd_pow_self n (by decide)
  have div : n ∣ m := (same.dvd_iff d).mp (dvd_refl n)
  have nz := (pos.trans inc).ne'
  refine ⟨Nat.primeFactors_mono div nz,fun sub => ?_⟩
  obtain ⟨r,prime,dv,fresh⟩ := fresh_factor pos inc same
  exact fresh (Nat.mem_primeFactors.mp (sub (Nat.mem_primeFactors.mpr ⟨prime,dv,nz⟩))).2.1

theorem large_factors {D K n : ℕ} (many : D+K ≤ #n.primeFactors) :
    D ≤ #(n.primeFactors \ Icc 1 K) := by
  have h := card_le_card (show n.primeFactors ⊆ (n.primeFactors \ Icc 1 K) ∪ Icc 1 K from
    fun x hx => by
      by_cases small : x ∈ Icc 1 K
      · exact mem_union_right _ small
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,small⟩))
  have bound := h.trans (card_union_le _ _)
  rw [Nat.card_Icc] at bound
  omega

theorem factors_of_quotient {b q K n : ℕ} (pos : 0 < b) (cap : b ≤ K)
    (value : n = b*q) : n.primeFactors \ Icc 1 K ⊆ q.primeFactors := by
  intro r hr
  obtain ⟨hr,big⟩ := mem_sdiff.mp hr
  obtain ⟨prime,dv,nz⟩ := Nat.mem_primeFactors.mp hr
  rw [value] at dv nz
  have gt : K < r := lt_of_not_ge fun small =>
    big (mem_Icc.mpr ⟨prime.pos,small⟩)
  exact Nat.mem_primeFactors.mpr ⟨prime,
    (prime.dvd_mul.mp dv).resolve_left (Nat.not_dvd_of_pos_of_lt pos (cap.trans_lt gt)),
    fun z => nz (by rw [z,mul_zero])⟩

#print axioms fresh_factor
#print axioms factor_growth
#print axioms large_factors
#print axioms factors_of_quotient
end Gap287.G23.Stall
