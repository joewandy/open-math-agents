import StallFactors

/-! Construct one reduced residue class for a whole finite family.
This stage is elementary. The use of Dirichlet comes later. -/
namespace Gap287.G23.Stall
open Finset

variable {ι : Type*} {S : Finset ι} {N : ι → ℕ → ℕ} {A t M p : ℕ}

structure Family (S : Finset ι) (N : ι → ℕ → ℕ) : Prop where
  pos : ∀ i ∈ S, ∀ t, 1 < t → 0 < N i t
  coprime : ∀ i ∈ S, ∀ t, 1 < t → t.Coprime (N i t)
  inc : ∀ i ∈ S, ∀ t p, 1 < t → t < p → N i t < N i p
  compatible : ∀ i ∈ S, ∀ t p M, 1 < t → 1 < p → t ≡ p [MOD M] → N i t ≡ N i p [MOD M]

def modulus (A : ℕ) (S : Finset ι) (N : ι → ℕ → ℕ) (t : ℕ) : ℕ :=
  A * ∏ i ∈ S, (N i t)^2

def seed (A : ℕ) (S : Finset ι) (N : ι → ℕ → ℕ) : ℕ → ℕ
  | 0 => A+1
  | d+1 =>
    let t := seed A S N d
    t + modulus A S N t

theorem mod_A (A : ℕ) (S : Finset ι) (N : ι → ℕ → ℕ) (t : ℕ) :
    A ∣ modulus A S N t := dvd_mul_right _ _

theorem mod_term (A : ℕ) (N : ι → ℕ → ℕ) (t : ℕ) {i : ι} (hi : i ∈ S) :
    (N i t)^2 ∣ modulus A S N t :=
  dvd_mul_of_dvd_right (dvd_prod_of_mem (fun j => (N j t)^2) hi) A

theorem Family.mod_pos (f : Family S N) (ha : 0 < A) (ht : 1 < t) :
    0 < modulus A S N t :=
  mul_pos ha (prod_pos fun i hi => pow_pos (f.pos i hi t ht) _)

theorem Family.mod_coprime (f : Family S N) (ht : 1 < t) (one : t ≡ 1 [MOD A]) :
    t.Coprime (modulus A S N t) := by
  have dv := (Nat.modEq_iff_dvd' ht.le).mp one.symm
  have c : t.Coprime A := Nat.Coprime.of_dvd_right dv
    ((Nat.coprime_self_sub_right ht.le).mpr (Nat.coprime_one_right _))
  exact c.mul_right (Nat.coprime_prod_right_iff.mpr fun i hi =>
    (f.coprime i hi t ht).pow_right _)

theorem Family.advance (f : Family S N) (ht : 1 < t) (inc : t < p)
    (same : t ≡ p [MOD modulus A S N t]) {i : ι} (hi : i ∈ S) :
    (N i t).primeFactors ⊂ (N i p).primeFactors :=
  factor_growth (f.pos i hi t ht) (f.inc i hi t p ht inc)
    (f.compatible i hi t p _ ht (ht.trans inc) (same.of_dvd (mod_term A N t hi)))

theorem Family.seed_ok (f : Family S N) (ha : 0 < A) (d : ℕ) :
    1 < seed A S N d ∧ seed A S N d ≡ 1 [MOD A] ∧
    ∀ i ∈ S, d ≤ #(N i (seed A S N d)).primeFactors := by
  induction d with
  | zero =>
    rw [seed]
    refine ⟨by omega,?_,fun i _ => Nat.zero_le _⟩
    exact ((Nat.modEq_iff_dvd' (show 1 ≤ A+1 by omega)).mpr (by simp)).symm
  | succ d ih =>
    let t := seed A S N d
    let m := modulus A S N t
    obtain ⟨ht,one,many⟩ := ih
    have lt : t < t+m := Nat.lt_add_of_pos_right (f.mod_pos ha ht)
    have eq : t ≡ t+m [MOD m] := (Nat.modEq_iff_dvd' lt.le).mpr (by simp)
    refine ⟨lt_of_lt_of_le ht lt.le,(eq.symm.of_dvd (mod_A A S N t)).trans one,?_⟩
    intro i hi
    exact (many i hi).trans_lt (card_lt_card (f.advance ht lt eq hi))

theorem Family.retain (f : Family S N) (ht : 1 < t) (hp : 1 < p)
    (same : t ≡ p [MOD modulus A S N t]) {i : ι} (hi : i ∈ S) :
    (N i t).primeFactors ⊆ (N i p).primeFactors := by
  have congr := f.compatible i hi t p _ ht hp (same.of_dvd (mod_term A N t hi))
  have dv := (congr.dvd_iff (dvd_pow_self (N i t) (by decide))).mp (dvd_refl _)
  exact Nat.primeFactors_mono dv (f.pos i hi p hp).ne'

#print axioms mod_A
#print axioms mod_term
#print axioms Family.mod_pos
#print axioms Family.mod_coprime
#print axioms Family.advance
#print axioms Family.seed_ok
#print axioms Family.retain
end Gap287.G23.Stall
