import CubicPrime

/-! A square-range certificate that strips complete bytes of zero
bits from the exponent of the modular half-power. -/
namespace Gap287.G23.FinitePower

/-- Eight primitive modular squarings per recursive step. -/
def squares (n x : ℕ) : ℕ → ℕ
  | 0 => x
  | i+1 =>
    Nat.mod (Nat.pow
      (Nat.mod (Nat.pow
        (Nat.mod (Nat.pow
          (Nat.mod (Nat.pow
            (Nat.mod (Nat.pow
              (Nat.mod (Nat.pow
                (Nat.mod (Nat.pow
                  (Nat.mod (Nat.pow (squares n x i) 2) n)
                2) n)
              2) n)
            2) n)
          2) n)
        2) n)
      2) n)
    2) n

theorem squares_spec (n a d i : ℕ) : squares n (a^d % n) i = a^(d * 2^(8*i)) % n := by
  induction i with
  | zero => simp [squares]
  | succ i ih =>
    rw [squares]
    change ((((((((squares n (a^d % n) i)^2 % n)^2 % n)^2 % n)^2 % n)^2 % n)^2 % n)^2 % n)^2 % n = _
    rw [ih,show 8*(i+1) = 8*i+8 by omega,pow_add (2:ℕ) (8*i) 8]
    simp only [← Nat.pow_mod,← pow_mul,Nat.mul_assoc]
    rfl

theorem half_factor {d e : ℕ} (he : 0 < e) (hd : 2^e ∣ d) :
    ((d/2)/2^(8*((e-1)/8))) * 2^(8*((e-1)/8)) = d/2 := by
  apply Nat.div_mul_cancel
  apply Nat.dvd_div_of_mul_dvd
  rw [← pow_succ']
  exact (pow_dvd_pow 2 (by omega)).trans hd

theorem half_power {q e : ℕ} (hq : 1 < q) (he : 0 < e) (hd : 2^e ∣ q-1) (a : ℕ) :
    squares q (CubicPrime.mp q a (((q-1)/2)/2^(8*((e-1)/8)))) ((e-1)/8) =
      a^((q-1)/2) % q := by
  rw [CubicPrime.mp_spec hq,squares_spec,half_factor he hd]

def test (q e a : ℕ) : Bool :=
  let F := 2^e
  let i := (e-1)/8
  decide (1 < q) && decide (0 < e) && decide ((q-1) % F = 0) &&
    decide (q ≤ F^2) && decide (squares q (CubicPrime.mp q a (((q-1)/2)/2^(8*i))) i = q-1)

theorem prime {q e a : ℕ} (h : test q e a = true) : q.Prime := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hq,he⟩,hd⟩,small⟩,power⟩ := h
  have dv := Nat.dvd_of_mod_eq_zero hd
  rw [half_power hq he dv] at power
  exact CubicPrime.square_range hq small fun _ hr hdiv =>
    CubicPrime.divisor hq he dv power hr hdiv

#print axioms squares_spec
#print axioms half_factor
#print axioms half_power
#print axioms prime
end Gap287.G23.FinitePower
