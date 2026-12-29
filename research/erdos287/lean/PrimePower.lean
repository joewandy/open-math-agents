import CubicPrime
import Mathlib.NumberTheory.LucasPrimality

/-!
A large prime power in the order modulo every prime divisor.
This adapts Jump.order_prime and G23.CubicPrime.divisor.
-/

namespace Gap287.G24
open G23.CubicPrime

/-- The order argument only uses the reduction modulo r of each
    certificate congruence. -/
theorem reducePower {q r : ℕ} (hq : 1 < q) (hd : r ∣ q) (a b : ℕ) :
    (mp q a b : ZMod r) = (a : ZMod r)^b := by
  rw [mp_spec hq, ← Nat.cast_pow]
  exact (ZMod.natCast_eq_natCast_iff ..).mpr (Nat.mod_mod_of_dvd _ hd)

theorem orderDivisor {q p t a h r : ℕ} (hq : 1 < q) (hp : p.Prime)
    (ht : 0 < t) (hh : h = mp q a (p^(t-1))) (pos : 0 < h)
    (cop : Nat.Coprime (h-1) q) (test : mp q h p = 1)
    (hr : r.Prime) (hd : r ∣ q) : p^t ∣ r-1 := by
  let _ : Fact r.Prime := ⟨hr⟩
  have half : (a : ZMod r) ^ (p^(t-1)) = h := by
    rw [← reducePower hq hd, ← hh]
  have nontrivial : (h : ZMod r) ≠ 1 := by
    intro eq
    have d : r ∣ h-1 := (ZMod.natCast_eq_zero_iff _ _).mp (by
      rw [Nat.cast_sub pos, eq, Nat.cast_one, sub_self])
    exact Nat.not_coprime_of_dvd_of_dvd hr.one_lt d hd cop
  have form : p^t = p^(t-1)*p := by rw [← pow_succ, Nat.sub_add_cancel ht]
  have full : (a : ZMod r) ^ (p^t) = 1 := by
    rw [form, pow_mul, half, ← reducePower hq hd, test, Nat.cast_one]
  have power : 0 < p^t := pow_pos hp.pos _
  have order : orderOf (a : ZMod r) = p^t := by
    apply orderOf_eq_of_pow_and_pow_div_prime power full
    intro s hs ds
    rw [(Nat.prime_dvd_prime_iff_eq hs hp).mp (hs.dvd_of_dvd_pow ds),
      form, Nat.mul_div_cancel _ hp.pos, half]
    exact nontrivial
  have unit : (a : ZMod r) ≠ 0 := by
    intro he
    rw [he, zero_pow power.ne'] at full
    exact zero_ne_one full
  rw [← order]
  exact ZMod.orderOf_dvd_card_sub_one unit

def checkPrime (q p t a : ℕ) : Bool :=
  let h := mp q a (p^(t-1))
  decide (1 < q) && decide (0 < t) && decide (q ≤ (p^t)^2) &&
  decide (0 < h) && decide (Nat.gcd (h-1) q = 1) && decide (mp q h p = 1)

theorem checkedPrime {q p t a : ℕ} (hp : p.Prime)
    (h : checkPrime q p t a = true) : q.Prime := by
  simp only [checkPrime, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hq, ht⟩, bound⟩, pos⟩, cop⟩, test⟩ := h
  exact square_range hq bound fun _ hr hd =>
    orderDivisor hq hp ht (a := a) rfl pos cop test hr hd

#print axioms reducePower
#print axioms orderDivisor
#print axioms checkedPrime
end Gap287.G24
