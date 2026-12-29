import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
The first numerical prime-square witness comes from the mmayasaurus archive
`Erdos287-Lean-Continuous-2-589e1051.zip`. We check it here from scratch.
The other witnesses were found by checks/squares.cpp. For each number a
single base suffices for every required divisor. All tests are kernel proofs.
-/
namespace Gap287
set_option maxRecDepth 65000
set_option exponentiation.threshold 2000

def P : ℕ := 1687029116 * 2 ^ 1715 + 1
def Z : ℕ := P ^ 2
def Q : ℕ := (Z + 1) / 2

/-- Binary powering, with a recursion bound for direct kernel evaluation. -/
def pm (n a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | j+1, d => ((pm n a j (d/2))^2 * a^(d%2)) % n

private lemma pm_spec (n a j d : ℕ) (hn : 1 < n) (h : d < 2 ^ j) :
    pm n a j d = a^d % n := by
  induction j generalizing d with
  | zero =>
    have : d = 0 := by simpa using h
    simp [this, pm, Nat.mod_eq_of_lt hn]
  | succ j ih =>
    rw [pow_succ] at h
    have hd : d / 2 < 2 ^ j := by omega
    rw [pm, ih _ hd, Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← pow_mul, ← pow_add,
      Nat.div_add_mod' d 2]

private theorem order_part {n r a j f e : ℕ} (hn : 1 < n) (hr : r.Prime) (hd : r ∣ n)
    (hb : n - 1 < 2 ^ j) (hfull : pm n a j (n-1) = 1) (hf : f.Prime)
    (hfactor : f^(e+1) ∣ n-1)
    (hshort : Nat.gcd (pm n a j ((n-1)/f) + n - 1) n = 1) :
    f^(e+1) ∣ r-1 := by
  let _ : Fact r.Prime := ⟨hr⟩
  have lift (x : ℕ) (hx : x < 2 ^ j) :
      (pm n a j x : ZMod r) = (a : ZMod r)^x := by
    rw [pm_spec _ _ _ _ hn hx, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff]
    exact Nat.mod_mod_of_dvd _ hd
  have he : (a : ZMod r)^(n-1) = 1 := by rw [← lift _ hb, hfull, Nat.cast_one]
  have ha : (a : ZMod r) ≠ 0 := by
    intro h
    rw [h, zero_pow (show n-1 ≠ 0 by omega)] at he
    exact zero_ne_one he
  have hnot : (a : ZMod r)^((n-1)/f) ≠ 1 := by
    intro h
    rw [← lift _ (lt_of_le_of_lt (Nat.div_le_self _ _) hb)] at h
    have hzero : r ∣ pm n a j ((n-1)/f) + n - 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (by omega), Nat.cast_add, h,
        (ZMod.natCast_eq_zero_iff _ _).mpr hd]
      simp
    have := Nat.dvd_gcd hzero hd
    rw [hshort] at this
    exact hr.not_dvd_one this
  have horder := ZMod.orderOf_dvd_card_sub_one ha
  obtain ⟨k,hk⟩ := orderOf_dvd_of_pow_eq_one he
  have hfk : ¬ f ∣ k := by
    rintro ⟨b, rfl⟩
    apply hnot
    rw [hk, ← Nat.mul_assoc, Nat.mul_right_comm, Nat.mul_div_cancel _ hf.pos,
      pow_mul, pow_orderOf_eq_one, one_pow]
  rw [hk] at hfactor
  exact (((hf.coprime_iff_not_dvd.mpr hfk).pow_left (e+1)).dvd_of_dvd_mul_right hfactor).trans horder

private structure Witness (n a j : ℕ) : Prop where
  large : 1 < n
  bits : n - 1 < 2 ^ j
  full : pm n a j (n-1) = 1

/-- Each prime divisor of n is one more than a multiple of F. -/
private def DivisorBound (n F : ℕ) : Prop :=
  ∀ r : ℕ, r.Prime → r ∣ n → F ∣ r-1

private lemma Witness.factor {n a j : ℕ} (w : Witness n a j)
    (f e : ℕ) (hf : Nat.Prime f) (hfactor : f^(e+1) ∣ n-1)
    (hg : Nat.gcd (pm n a j ((n-1)/f) + n - 1) n = 1) :
    DivisorBound n (f^(e+1)) :=
  fun _ hr hd => order_part w.large hr hd w.bits w.full hf hfactor hg

private lemma DivisorBound.mul {n x y : ℕ} (hx : DivisorBound n x)
    (hy : DivisorBound n y) (h : Nat.Coprime x y) : DivisorBound n (x*y) :=
  fun r hr hd => h.mul_dvd_of_dvd_of_dvd (hx r hr hd) (hy r hr hd)

private lemma DivisorBound.prime {n x : ℕ} (hx : DivisorBound n x) (hn : 1 < n)
    (hsize : n ≤ x^2) : n.Prime := by
  by_contra h
  have hr := Nat.minFac_prime (Nat.ne_of_gt hn)
  have hd := Nat.minFac_dvd n
  have hl := lt_of_le_of_lt (Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt)
    (hx _ hr hd)) (Nat.sub_lt hr.pos (by decide : 0 < 1))
  exact (Nat.pow_lt_pow_left hl (by decide : (2:ℕ) ≠ 0)).not_ge
    ((Nat.minFac_sq_le_self (Nat.zero_lt_of_lt hn) h).trans hsize)

def P₁ : ℕ := 2531238311 * 2 ^ 1715 + 1
def Z₁ : ℕ := P₁ ^ 2
def Q₁ : ℕ := (Z₁ + 1) / 2

def P₂ : ℕ := 1898890500 * 2 ^ 1716 + 1
def Z₂ : ℕ := P₂ ^ 2
def Q₂ : ℕ := (Z₂ + 1) / 2

set_option maxHeartbeats 0

theorem p_prime : P.Prime := by
  have w : Witness P 3 1800 := by constructor <;> decide +kernel
  have h0 := w.factor 2 1716 Nat.prime_two (by decide +kernel) (by decide +kernel)
  exact h0.prime w.large (by decide +kernel)

theorem q_prime : Q.Prime := by
  have w : Witness Q 11 3600 := by constructor <;> decide +kernel
  have h0 := w.factor 2 1716 Nat.prime_two (by decide +kernel) (by decide +kernel)
  have h1 := h0.mul (w.factor 23 0 (by norm_num) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)
  have h2 := h1.mul (w.factor 83 0 (by norm_num) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)
  have h3 := h2.mul (w.factor 220931 0 (by norm_num) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)
  exact h3.prime w.large (by decide +kernel)

theorem p₁_prime : P₁.Prime := by
  have w : Witness P₁ 3 1800 := by constructor <;> decide +kernel
  have h0 := w.factor 2 1714 Nat.prime_two (by decide +kernel) (by decide +kernel)
  exact h0.prime w.large (by decide +kernel)

theorem q₁_prime : Q₁.Prime := by
  have w : Witness Q₁ 13 3600 := by constructor <;> decide +kernel
  have h0 := w.factor 2 1714 Nat.prime_two (by decide +kernel) (by decide +kernel)
  have h1 := h0.mul (w.factor 7 0 (by norm_num) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)
  have h2 := h1.mul (w.factor 19 0 (by norm_num) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)
  have h3 := h2.mul (w.factor 601 0 (by norm_num) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)
  have h4 := h3.mul (w.factor 31667 0 (by norm_num) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)
  exact h4.prime w.large (by decide +kernel)

theorem p₂_prime : P₂.Prime := by
  have w : Witness P₂ 11 1800 := by constructor <;> decide +kernel
  have h0 := w.factor 2 1715 Nat.prime_two (by decide +kernel) (by decide +kernel)
  exact h0.prime w.large (by decide +kernel)

theorem q₂_prime : Q₂.Prime := by
  have w : Witness Q₂ 7 3600 := by constructor <;> decide +kernel
  have h0 := w.factor 2 1717 Nat.prime_two (by decide +kernel) (by decide +kernel)
  have h1 := h0.mul (w.factor 3 0 (by norm_num) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)
  have h2 := h1.mul (w.factor 5 2 (by norm_num) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)
  have h3 := h2.mul (w.factor 13 0 (by norm_num) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)
  have h4 := h3.mul (w.factor 97379 0 (by norm_num) (by decide +kernel) (by decide +kernel))
    (by decide +kernel)
  exact h4.prime w.large (by decide +kernel)

#print axioms p_prime
#print axioms q_prime
#print axioms p₁_prime
#print axioms q₁_prime
#print axioms p₂_prime
#print axioms q₂_prime
end Gap287
