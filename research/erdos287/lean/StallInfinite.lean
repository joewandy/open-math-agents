import StallUniform

/-! Dirichlet supplies arbitrarily large primes in the prescribed
class. The result is uniform over all listed exponents. -/
namespace Gap287.G23.Stall
open Finset

variable {A K G D p : ℕ}

theorem exists_prime (ha : 0 < A) (K G D B : ℕ) :
    ∃ p : ℕ, B < p ∧ p.Prime ∧ A ∣ p-1 ∧ Many K G D p := by
  obtain ⟨pos,unit⟩ := reduced ha K G D
  obtain ⟨p,large,prime,congr⟩ := Nat.forall_exists_prime_gt_and_modEq B pos.ne' unit
  exact ⟨p,large,prime,class_one ha prime.one_lt congr,class_many ha prime.one_lt congr⟩

theorem infinite_many (ha : 0 < A) (K G D B : ℕ) :
    Set.Infinite {p : ℕ | p.Prime ∧ A ∣ p-1 ∧ B < p ∧ Many K G D p} := by
  refine Set.infinite_iff_exists_gt.mpr fun n => ?_
  obtain ⟨p,lt,prime,dv,many⟩ := exists_prime ha K G D (max n B)
  exact ⟨p,⟨prime,dv,(le_max_right _ _).trans_lt lt,many⟩,(le_max_left _ _).trans_lt lt⟩

theorem not_power {q : ℤ} (many : 2 ≤ #(q.natAbs.primeFactors \ Icc 1 K)) :
    ¬ Prime q ∧ ∀ r : ℕ, r.Prime → ∀ e : ℕ, q.natAbs ≠ r^e := by
  have two : 2 ≤ #q.natAbs.primeFactors := many.trans (card_le_card sdiff_subset)
  constructor
  · intro prime
    rw [(Int.prime_iff_natAbs_prime.mp prime).primeFactors,card_singleton] at two
    omega
  · intro r prime e eq
    rw [eq] at two
    by_cases z : e = 0
    · simp [z] at two
    rw [Nat.primeFactors_pow r z,prime.primeFactors,card_singleton] at two
    omega

theorem infinite_no_powers (ha : 0 < A) (K G B : ℕ) :
    Set.Infinite {p : ℕ | p.Prime ∧ A ∣ p-1 ∧ B < p ∧
      ∀ a : ℕ, 1 ≤ a → a ≤ K → ∀ b : ℕ, 1 ≤ b → b ≤ K →
      ∀ g : ℕ, 1 ≤ g → g ≤ G → ∀ q : ℤ,
      |(a:ℤ)*(p:ℤ)^g - (b:ℤ)*q| = 1 →
      ¬ Prime q ∧ ∀ r : ℕ, r.Prime → ∀ e : ℕ, q.natAbs ≠ r^e} := by
  refine (infinite_many ha K G 2 B).mono ?_
  rintro p ⟨prime,dv,large,many⟩
  refine ⟨prime,dv,large,?_⟩
  intro a ha₁ ha₂ b hb₁ hb₂ g hg₁ hg₂ q gap
  exact not_power (many a ha₁ ha₂ b hb₁ hb₂ g hg₁ hg₂ q gap)

theorem square_obstruction (ha : 0 < A) (K : ℕ) :
    Set.Infinite {p : ℕ | p.Prime ∧ A ∣ p-1 ∧ 2^(18*(A+1)) < p ∧
      ∀ a : ℕ, 1 ≤ a → a ≤ K → ∀ b : ℕ, 1 ≤ b → b ≤ K →
      ∀ q : ℤ, |(a:ℤ)*(p:ℤ)^2 - (b:ℤ)*q| = 1 → ¬ Prime q} := by
  refine (infinite_no_powers ha K 2 (2^(18*(A+1)))).mono ?_
  rintro p ⟨prime,dv,large,blocked⟩
  refine ⟨prime,dv,large,?_⟩
  intro a ha₁ ha₂ b hb₁ hb₂ q gap
  exact (blocked a ha₁ ha₂ b hb₁ hb₂ 2 (by decide) le_rfl q gap).1

#print axioms exists_prime
#print axioms infinite_many
#print axioms not_power
#print axioms infinite_no_powers
#print axioms square_obstruction
end Gap287.G23.Stall
