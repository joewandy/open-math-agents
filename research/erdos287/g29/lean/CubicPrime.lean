import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A primality certificate combining the square and cubic ranges for
a known power of two dividing the predecessor. All witness checks
reduce by natural-number computation in the Lean kernel.
-/

namespace Gap287.G23.CubicPrime

-- Modular powering and the order calculation adapt the checked
-- prefix certificate in sloan/finite/Prefix.lean, lines 20–104.
/-- Six modular squarings per digit. Using the primitive Nat operations
    allows reduction of certificates directly in the kernel. -/
def digits (n a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | j+1, d =>
    -- Compute y^64 * a^(d%64) mod n, reducing after each square.
    Nat.mod (Nat.mul
      (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow
        (Nat.mod (Nat.pow (Nat.mod (Nat.pow (digits n a j (Nat.div d 64)) 2) n)
          2) n) 2) n) 2) n) 2) n) 2)
      (Nat.pow a (Nat.mod d 64))) n

private theorem digits_spec (n a j d : ℕ) (hn : 1 < n) (hd : d < 64 ^ j) :
    digits n a j d = a^d % n := by
  induction j generalizing d with
  | zero =>
    have : d = 0 := by simpa using hd
    simp [this, digits, Nat.mod_eq_of_lt hn]
  | succ j ih =>
    rw [pow_succ] at hd
    have hi : d / 64 < 64 ^ j := by omega
    rw [digits]
    change (((((((digits n a j (d/64))^2 % n)^2 % n)^2 % n)^2 % n)^2 % n)^2 *
      a^(d%64)) % n = _
    rw [ih _ hi, Nat.mul_mod]
    simp only [← Nat.pow_mod, ← pow_mul, Nat.mul_assoc]
    rw [← Nat.mul_mod, ← pow_add]
    exact congrArg (fun e => a^e % n) (Nat.div_add_mod' d 64)

def mp (n a d : ℕ) : ℕ := digits n a (d.log2/6+1) d

theorem mp_spec {n : ℕ} (hn : 1 < n) (a d : ℕ) : mp n a d = a^d % n := by
  apply digits_spec _ _ _ _ hn
  rw [show (64:ℕ) = 2^6 by decide, ← pow_mul]
  exact Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

/-- The half-power identity forces each prime divisor to be 1 modulo 2^e. -/
theorem divisor {n e a r : ℕ} (hn : 1 < n) (he : 0 < e) (hd : 2^e ∣ n - 1)
    (hc : a ^ ((n - 1) / 2) % n = n - 1) (hr : r.Prime) (hdiv : r ∣ n) :
    2 ^ e ∣ r - 1 := by
  let _ : Fact r.Prime := ⟨hr⟩
  have h2 : 2 ∣ n - 1 := dvd_trans (dvd_pow_self 2 he.ne') hd
  have hr2 : 2 < r := by
    have := hr.two_le
    by_contra! hh
    rw [show r = 2 by omega] at hdiv
    omega
  have hm : (a : ZMod r)^((n-1)/2) = -1 := by
    rw [← Nat.cast_pow]
    have hmod : ((a^((n-1)/2) : ℕ) : ZMod r) = ((a^((n-1)/2) % n : ℕ) : ZMod r) :=
      (ZMod.natCast_eq_natCast_iff ..).mpr (Nat.mod_mod_of_dvd _ hdiv).symm
    rw [hmod, hc, Nat.cast_sub (by omega), (ZMod.natCast_eq_zero_iff _ _).mpr hdiv]
    simp
  have hfull : (a : ZMod r)^(n-1) = 1 := by
    calc
      _ = ((a : ZMod r)^((n-1)/2))^2 := by rw [← pow_mul, Nat.div_mul_cancel h2]
      _ = 1 := by rw [hm]; ring
  have ha : (a : ZMod r) ≠ 0 := by
    intro heq
    rw [heq, zero_pow (by omega : n-1 ≠ 0)] at hfull
    exact zero_ne_one hfull
  obtain ⟨k,hk⟩ := orderOf_dvd_of_pow_eq_one hfull
  have hodd : ¬ 2 ∣ k := by
    rintro ⟨b,rfl⟩
    rw [hk, ← Nat.mul_assoc, Nat.mul_right_comm, Nat.mul_div_cancel _ (by decide : 0 < 2),
      pow_mul, pow_orderOf_eq_one, one_pow] at hm
    have hz : (2 : ZMod r) = 0 := by
      have := congrArg (fun u : ZMod r => u + 1) hm
      simp only [neg_add_cancel] at this
      simpa only [one_add_one_eq_two] using this
    have hrd : r ∣ 2 := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using hz)
    exact (Nat.le_of_dvd (by decide : 0 < 2) hrd).not_gt hr2
  rw [hk] at hd
  have ho := ZMod.orderOf_dvd_card_sub_one ha
  exact (((Nat.prime_two.coprime_iff_not_dvd.mpr hodd).pow_left e).dvd_of_dvd_mul_right hd).trans ho

/-- Two ways to exclude a square without using truncated subtraction.
For a negative discriminant z can be zero. -/
def gap (u v z : ℕ) : Bool :=
  decide (u^2 < 4 * v) ||
  (decide (4 * v + z^2 < u^2) && decide (u^2 < 4 * v + (z + 1)^2))

theorem gap_sound {u v z : ℕ} (h : gap u v z = true) (k : ℕ) :
    u^2 ≠ 4 * v + k^2 := by
  simp only [gap, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  intro eq
  rw [eq] at h
  rcases h with below | ⟨lower, upper⟩
  · omega
  · have l : z^2 < k^2 := by omega
    have r : k^2 < (z + 1)^2 := by omega
    rw [Nat.pow_lt_pow_iff_left (by decide : (2 : ℕ) ≠ 0)] at l r
    omega

private theorem low_digit {F x y : ℕ} (xp : 1 ≤ x) (yp : 1 ≤ y)
    (cap : 1 + F * (x + y + F * (x * y)) < F^3) :
    x + y < F := by
  have basic : x + y ≤ x * y + 1 := by
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le xp
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le yp
    nlinarith
  by_contra! h
  have bound : F^2 ≤ x + y + F * (x * y) := by
    calc
      _ = F * F := pow_two F
      _ ≤ F * (x * y + 1) := Nat.mul_le_mul_left _ (h.trans basic)
      _ = F + F * (x * y) := by ring
      _ ≤ _ := Nat.add_le_add_right h _
  have big := Nat.mul_le_mul_left F bound
  rw [← pow_succ'] at big
  exact cap.not_ge (big.trans (Nat.le_add_left _ _))

/-- If every prime divisor is 1 modulo F, a nonsquare certificate
excludes compositeness throughout the strict cubic range. -/
theorem arithmetic {q F z : ℕ} (hq : 1 < q) (hF : 0 < F) (hd : F ∣ q - 1)
    (all : ∀ r : ℕ, r.Prime → r ∣ q → F ∣ r - 1)
    (cap : q < F^3)
    (cert : gap (((q - 1) / F) % F) (((q - 1) / F) / F) z = true) :
    q.Prime := by
  by_contra composite
  let r := q.minFac
  let s := q / r
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have rd : r ∣ q := Nat.minFac_dvd _
  have eq : r * s = q := Nat.mul_div_cancel' rd
  have order : r ≤ s := Nat.minFac_le_div (by omega) composite
  have rp := hr.one_lt
  have sp : 1 < s := rp.trans_le order
  have right : F ∣ s - 1 := by
    have rel : q - 1 = (r - 1) * s + (s - 1) := by
      have t : r * s = (r - 1) * s + s := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ r)]
      omega
    rw [rel] at hd
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (all r hr rd) s)).mpr hd
  obtain ⟨x, hx⟩ := all r hr rd
  obtain ⟨y, hy⟩ := right
  have xp : 1 ≤ x := by
    by_contra! h
    rw [show x = 0 by omega, Nat.mul_zero] at hx
    omega
  have yp : 1 ≤ y := by
    by_contra! h
    rw [show y = 0 by omega, Nat.mul_zero] at hy
    omega
  have xy : x ≤ y := Nat.le_of_mul_le_mul_left (by omega) hF
  have prod : q = 1 + F * (x + y + F * (x * y)) := by
    calc
      q = r * s := eq.symm
      _ = (1 + F * x) * (1 + F * y) := by congr 1 <;> omega
      _ = _ := by ring
  have small := low_digit xp yp (prod ▸ cap)
  have divide : (q - 1) / F = x + y + F * (x * y) := by
    rw [prod, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ hF]
  rw [divide, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small,
    Nat.add_mul_div_left _ _ hF, Nat.div_eq_of_lt small, Nat.zero_add] at cert
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le xy
  exact gap_sound cert k (by ring)

/-- The cubic certificate with a direct modular-power hypothesis. -/
theorem criterion {q e a z : ℕ} (hq : 1 < q) (he : 0 < e)
    (hd : 2^e ∣ q - 1) (cap : q < (2^e)^3)
    (cert : gap (((q - 1) / 2^e) % 2^e) (((q - 1) / 2^e) / 2^e) z = true)
    (power : a ^ ((q - 1) / 2) % q = q - 1) :
    q.Prime :=
  arithmetic hq (Nat.pow_pos (by decide)) hd
    (fun _ hr hdiv => divisor hq he hd power hr hdiv) cap cert

/-- In the smaller range the prime divisors are already too large
for a composite. No discriminant test is needed there. -/
theorem square_range {q F : ℕ} (hq : 1 < q) (cap : q ≤ F^2)
    (all : ∀ r : ℕ, r.Prime → r ∣ q → F ∣ r - 1) : q.Prime := by
  by_contra composite
  have hr := Nat.minFac_prime (by omega : q ≠ 1)
  have hd := all q.minFac hr (Nat.minFac_dvd q)
  have large := Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt) hd
  have gt : F < q.minFac := by have := hr.one_lt; omega
  exact (Nat.pow_lt_pow_left gt (by decide : (2 : ℕ) ≠ 0)).not_ge
    ((Nat.minFac_sq_le_self (by omega) composite).trans cap)

/-- Input order is candidate, binary exponent, half-power base and square bracket. -/
def test (q e a z : ℕ) : Bool :=
  let F := 2^e
  let T := (q - 1) / F
  decide (1 < q) && decide (0 < e) && decide ((q - 1) % F = 0) &&
  decide (q < F^3) && (decide (q ≤ F^2) || gap (T % F) (T / F) z) &&
  decide (mp q a ((q - 1) / 2) = q - 1)

theorem prime {q e a z : ℕ} (h : test q e a z = true) : q.Prime := by
  simp only [test, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hq, he⟩, hd⟩, cap⟩, cert⟩, power⟩ := h
  rw [mp_spec hq] at power
  have divides := Nat.dvd_of_mod_eq_zero hd
  rcases cert with small | cert
  · exact square_range hq small (fun _ hr hdiv => divisor hq he divides power hr hdiv)
  · exact criterion hq he divides cap cert power

/-- Check the square-range branch and each discriminant branch.
At F = 8 the two cubic discriminants are -3 and 5. -/
theorem examples : Nat.Prime 17 ∧ Nat.Prime 73 ∧ Nat.Prime 89 := by
  refine ⟨prime (e := 3) (a := 3) (z := 0) ?_, prime (e := 3) (a := 5) (z := 0) ?_,
    prime (e := 3) (a := 3) (z := 2) ?_⟩
  all_goals decide +kernel

/-- Refuse equalities at either square endpoint, an incorrect bracket
and an incorrect base. -/
theorem rejects : gap 4 4 0 = false ∧ gap 3 2 0 = false ∧ gap 3 2 1 = false ∧
    test 89 3 3 1 = false ∧ test 89 3 1 2 = false := by
  decide +kernel

#print axioms digits_spec
#print axioms mp_spec
#print axioms divisor
#print axioms gap_sound
#print axioms low_digit
#print axioms arithmetic
#print axioms criterion
#print axioms square_range
#print axioms prime
#print axioms examples
#print axioms rejects

end Gap287.G23.CubicPrime
