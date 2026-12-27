import Mathlib

/-!
Clear a collection of distinct prime denominators with their product.
Different subsets give distinct nonnegative integers. A collision modulo
p forces p to divide a bounded nonzero difference of these integers.
-/

noncomputable section
namespace Gap287.G23.OddSupport

open Finset Real
open scoped Classical

variable {C V W P : Finset ℕ} {x n p : ℕ} {a : ℝ}

def invMod (p j : ℕ) : ZMod p := (j:ZMod p)⁻¹

def num (C V : Finset ℕ) : ℕ := ∑ j ∈ V, ∏ r ∈ C.erase j, r

theorem num_test (pr : ∀ j ∈ C, j.Prime) (inC : p ∈ C) (V : Finset ℕ) :
    p ∣ num C V ↔ p ∉ V := by
  have rest (S : Finset ℕ) (out : p ∉ S) : p ∣ num C S := by
    refine dvd_sum fun j hj => dvd_prod_of_mem (fun r : ℕ => r) (mem_erase.mpr ⟨?_,inC⟩)
    exact fun eq => out (eq.symm ▸ hj)
  refine ⟨fun div hv => ?_, rest V⟩
  have all := rest (V.erase p) (notMem_erase _ _)
  unfold num at div all
  rw [← sum_erase_add _ _ hv] at div
  obtain ⟨j,hj,dj⟩ := (Prime.dvd_finsetProd_iff (pr p inC).prime (fun r : ℕ => r)).mp
    ((Nat.dvd_add_iff_right all).mpr div)
  exact (mem_erase.mp hj).1
    ((Nat.prime_dvd_prime_iff_eq (pr p inC) (pr j (mem_erase.mp hj).2)).mp dj).symm

theorem num_injective (pr : ∀ j ∈ C, j.Prime) (vs : V ⊆ C) (ws : W ⊆ C)
    (eq : num C V = num C W) : V = W := by
  ext j
  by_cases hj : j ∈ C
  · rw [← not_iff_not, ← num_test pr hj, ← num_test pr hj, eq]
  · exact iff_of_false (fun h => hj (vs h)) (fun h => hj (ws h))

theorem prime_card (band : ∀ j ∈ C, j.Prime ∧ j ≤ x) : #C ≤ x := by
  have sub : C ⊆ Icc 1 x :=
    fun j hj => mem_Icc.mpr ⟨(band j hj).1.pos, (band j hj).2⟩
  simpa [Nat.card_Icc] using card_le_card sub

theorem num_le (band : ∀ j ∈ C, j.Prime ∧ j ≤ x) (sub : V ⊆ C) :
    num C V ≤ x * ∏ j ∈ C, j := by
  calc
    _ ≤ ∑ _j ∈ V, ∏ i ∈ C, i := by
      refine sum_le_sum fun j _ => ?_
      apply prod_le_prod_of_subset_of_one_le (erase_subset _ _) (fun _ _ => Nat.zero_le _)
      exact fun i hi _ => (band i hi).1.pos
    _ ≤ _ := by
      rw [sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ ((card_le_card sub).trans (prime_card band))

/-- The elementary Chebyshev bound suffices for the upper size of a
cleared numerator. No estimate for a short interval enters this step. -/
theorem numerator_log (band : ∀ j ∈ C, j.Prime ∧ j ≤ x) (xp : 0 < x) :
    log ((x * ∏ j ∈ C, j : ℕ) : ℝ) ≤ 2*x := by
  have xx : 0 < (x:ℝ) := by exact_mod_cast xp
  have pp (j) (hj : j ∈ C) : 0 < (j:ℝ) := by exact_mod_cast (band j hj).1.pos
  have sub : C ⊆ x.primesLE :=
    fun j hj => Nat.mem_primesLE.mpr ⟨(band j hj).2,(band j hj).1⟩
  have th : ∑ j ∈ C, log (j:ℝ) ≤ log 4 * x := by
    refine le_trans ?_ (Chebyshev.theta_le_log4_mul_x xx.le)
    rw [Chebyshev.theta_eq_sum_primesLE_log]
    exact sum_le_sum_of_subset_of_nonneg sub fun j hj _ =>
      log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hj).2.one_lt.le)
  have l4 : log 4 ≤ 3/2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have lx : log (x:ℝ) ≤ x/2 := by
    have h := log_le_sub_one_of_pos (show 0 < (x:ℝ)/2 by positivity)
    rw [log_div xx.ne' (by norm_num)] at h
    linarith [Real.log_two_lt_d9]
  rw [Nat.cast_mul, Nat.cast_prod, log_mul xx.ne' (prod_pos pp).ne',
    log_prod (fun j hj => (pp j hj).ne')]
  linarith only [lx, th, mul_le_mul_of_nonneg_right l4 xx.le]

theorem num_mod (band : ∀ j ∈ C, j.Prime ∧ j ≤ x) (sub : V ⊆ C)
    (pp : p.Prime) (big : x < p) :
    (num C V : ZMod p) = ((∏ j ∈ C, j : ℕ):ZMod p) * ∑ j ∈ V, invMod p j := by
  let : Fact p.Prime := ⟨pp⟩
  rw [num, Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have info := band j (sub hj)
  have nz : (j:ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun div => (info.2.trans_lt big).not_ge (Nat.le_of_dvd info.1.pos div)
  rw [← prod_erase_mul C (fun k => k) (sub hj), Nat.cast_mul, mul_assoc,
    invMod, mul_inv_cancel₀ nz, mul_one]

theorem few_moduli (primes : ∀ p ∈ P, p.Prime ∧ 2*a/3 ≤ log p)
    (ap : 0 < a) {M : ℕ} (mp : 0 < M) (size : log M ≤ 2*x)
    (div : ∀ p ∈ P, p ∣ M) : (#P:ℝ) ≤ 3*x/a := by
  have bound := Nat.le_of_dvd mp (prod_primes_dvd _ (fun p hp => (primes p hp).1.prime) div)
  have pp (p) (hp : p ∈ P) : 0 < (p:ℝ) := by exact_mod_cast (primes p hp).1.pos
  have lb : (#P:ℝ)*(2*a/3) ≤ 2*x := by
    calc
      _ = ∑ _p ∈ P, 2*a/3 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ P, log (p:ℝ) := sum_le_sum fun p hp => (primes p hp).2
      _ ≤ log M := by
        rw [← log_prod (fun p hp => (pp p hp).ne')]
        apply log_le_log (prod_pos pp)
        rw [← Nat.cast_prod]
        exact_mod_cast bound
      _ ≤ _ := size
  exact (le_div_iff₀ ap).mpr (by linarith only [lb])

theorem off_diagonal (band : ∀ j ∈ C, j.Prime ∧ j ≤ x) (xp : 0 < x)
    (tests : ∀ p ∈ P, p.Prime ∧ x < p ∧ 2*a/3 ≤ log p) (ap : 0 < a)
    (vs : V ⊆ C) (ws : W ⊆ C) (ne : V ≠ W) :
    (#(P.filter (fun p => (∑ j ∈ V, invMod p j) = ∑ j ∈ W, invMod p j)) : ℝ) ≤
      3*x/a := by
  let M := ((num C W:ℤ) - num C V).natAbs
  have neq : num C V ≠ num C W := fun eq => ne (num_injective (fun j hj => (band j hj).1) vs ws eq)
  have mp : 0 < M := by unfold M; omega
  have size : M ≤ x * ∏ j ∈ C, j := by
    have hv := num_le band vs
    have hw := num_le band ws
    unfold M
    omega
  refine few_moduli (fun p hp => ⟨(tests p (mem_filter.mp hp).1).1,
    (tests p (mem_filter.mp hp).1).2.2⟩) ap mp
      ((log_le_log (by exact_mod_cast mp) (by exact_mod_cast size)).trans
        (numerator_log band xp)) ?_
  intro p hp
  obtain ⟨inside, eq⟩ := mem_filter.mp hp
  obtain ⟨pp,big,_⟩ := tests p inside
  have same : (num C V : ZMod p) = (num C W : ZMod p) := by
    rw [num_mod band vs pp big, num_mod band ws pp big, eq]
  exact Int.natCast_dvd.mp ((ZMod.natCast_eq_natCast_iff _ _ _).mp same).dvd

#print axioms num_test
#print axioms num_injective
#print axioms prime_card
#print axioms num_le
#print axioms numerator_log
#print axioms num_mod
#print axioms few_moduli
#print axioms off_diagonal
end Gap287.G23.OddSupport
end
