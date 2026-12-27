import Mathlib

/-! Choose four small pairwise coprime bases avoiding the active prime. -/

namespace Gap287.G23.Reserve
open Nat

abbrev Four (p a b c d : ℕ) : Prop :=
  2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ c ∧ 2 ≤ d ∧ a.Coprime b ∧ c.Coprime d ∧
  (a*b).Coprime (c*d) ∧ a*b*(c*d) ∣ 15015 ∧ p.Coprime (a*b*(c*d))

variable {p q : ℕ}

theorem select_four (hp : p.Prime) : ∃ a b c d, Four p a b c d := by
  by_cases t : p = 3
  · subst p
    exact ⟨5,7,11,13,by decide⟩
  by_cases f : p = 5
  · subst p
    exact ⟨3,7,11,13,by decide⟩
  by_cases g : p = 7
  · subst p
    exact ⟨3,5,11,13,by decide⟩
  by_cases e : p = 11
  · subst p
    exact ⟨3,5,7,13,by decide⟩
  have cop : p.Coprime (3*5*(7*11)) :=
    ((coprime_primes hp (by decide : Nat.Prime 3)).mpr t).mul_right
      ((coprime_primes hp (by decide : Nat.Prime 5)).mpr f) |>.mul_right
        (((coprime_primes hp (by decide : Nat.Prime 7)).mpr g).mul_right
          ((coprime_primes hp (by decide : Nat.Prime 11)).mpr e))
  exact ⟨3,5,7,11,by decide,by decide,by decide,by decide,by decide,by decide,
    by decide,by decide,cop⟩

theorem clean_prime (hj : q.Prime) (lo : 13 < q) : q.Coprime 15015 := by
  rw [show (15015:ℕ) = (3*5)*(7*11)*13 by decide]
  exact (((coprime_primes hj (by decide : Nat.Prime 3)).mpr (by omega)).mul_right
    ((coprime_primes hj (by decide : Nat.Prime 5)).mpr (by omega)) |>.mul_right
    (((coprime_primes hj (by decide : Nat.Prime 7)).mpr (by omega)).mul_right
    ((coprime_primes hj (by decide : Nat.Prime 11)).mpr (by omega)))).mul_right
    ((coprime_primes hj (by decide : Nat.Prime 13)).mpr (by omega))

structure Gates (p : ℕ) (A : ℝ) where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  low : A < a ∧ A < b ∧ A < c ∧ A < d
  one : a.Coprime b
  two : c.Coprime d
  cop : (a*b).Coprime (c*d)
  free : p.Coprime (a*b*(c*d))
  odd : Nat.Coprime 2 (a*b*(c*d))
  labels : ∀ j : ℕ, j.Prime → 13 < j → j.Coprime (a*b*(c*d))
  small : ((a*b*(c*d):ℕ):ℝ) ≤ (2*A)^14

theorem choose_gates (hp : p.Prime) {A : ℝ} (lo : 2 ≤ A) : Nonempty (Gates p A) := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,one,two,cop,dv,free⟩ := select_four hp
  let k := log 2 ⌊A⌋₊ + 1
  have ap : 0 < A := by linarith
  have small : ((2^k:ℕ):ℝ) ≤ 2*A := by
    have fp : 0 < ⌊A⌋₊ := Nat.floor_pos.mpr (by linarith)
    have le := (Nat.cast_le (α := ℝ) |>.mpr (pow_log_le_self 2 fp.ne')).trans
      (Nat.floor_le ap.le)
    rw [show k = log 2 ⌊A⌋₊+1 by rfl,pow_succ',Nat.cast_mul,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left le (by norm_num)
  have high (r : ℕ) (hr : 2 ≤ r) : A < ((r^k:ℕ):ℝ) := by
    have big : ⌊A⌋₊ < 2^k := lt_pow_succ_log_self (by decide : 1 < 2) _
    exact (Nat.floor_lt ap.le).mp (big.trans_le (Nat.pow_le_pow_left hr _))
  have power : a^k*b^k*(c^k*d^k) = (a*b*(c*d))^k := by simp only [mul_pow]
  refine ⟨⟨a^k,b^k,c^k,d^k,⟨high a ha,high b hb,high c hc,high d hd⟩,
    one.pow _ _,two.pow _ _,?_,?_,?_,?_,?_⟩⟩
  · rw [← mul_pow,← mul_pow]
    exact cop.pow _ _
  · rw [power]
    exact free.pow_right _
  · rw [power]
    exact ((by decide : Nat.Coprime 2 15015).of_dvd_right dv).pow_right _
  · intro j hj large
    rw [power]
    exact ((clean_prime hj large).of_dvd_right dv).pow_right _
  · have le : a*b*(c*d) ≤ 2^14 := (Nat.le_of_dvd (by decide) dv).trans (by decide)
    rw [power]
    have c1 := Nat.pow_le_pow_left le k
    rw [← pow_mul,mul_comm 14 k,pow_mul] at c1
    exact (Nat.cast_le.mpr c1).trans (by rw [Nat.cast_pow]; exact pow_le_pow_left₀ (by positivity) small _)

#print axioms select_four
#print axioms clean_prime
#print axioms choose_gates
end Gap287.G23.Reserve
