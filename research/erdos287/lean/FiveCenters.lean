import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic

/-!
A five-center implication for adjacent integers with marked divisors.
The divisor on each chosen neighbor is preserved in the construction.
The two residue classes modulo 165 need no further parity assumption.
-/

namespace Gap287.FiveCenters

abbrev Index (i : ℕ) : Prop := 2 ≤ i ∧ i ≤ 6

variable {x d n y m : ℕ}

private theorem scale (h : d ∣ n) (k : ℕ) (eq : k*n = y) : d ∣ y := by
  rw [← eq]
  exact h.trans (Nat.dvd_mul_left ..)

private theorem cancel (h : d ∣ n) (cop : d.Coprime 165)
    (den : m ∣ 165) (k : ℕ) (eq : k*n = m*y) : d ∣ y :=
  (cop.of_dvd_right den).dvd_of_dvd_mul_left (scale h k eq)

/-- Fix one actual divisor at each center. Two distinct centers provide
the divisors of a consecutive pair. Both signs of 31 mod 165 are allowed. -/
theorem pair (res : x % 165 = 31 ∨ x % 165 = 134) (f : ℕ → ℕ)
    (unit : ∀ i, Index i → (f i).Coprime 165)
    (hit : ∀ i, Index i → f i ∣ i*x-1 ∨ f i ∣ i*x+1) :
    ∃ n i j : ℕ, (Index i ∧ Index j ∧ i ≠ j) ∧ (2*x ≤ n ∧ n+1 ≤ 6*x+3) ∧
      f i ∣ n ∧ f j ∣ n+1 := by
  have low : 31 ≤ x := by omega
  have three := hit 3 (by decide)
  have four := hit 4 (by decide)
  have five := hit 5 (by decide)
  have six := hit 6 (by decide)
  rcases hit 2 (by decide) with h2|h2
  · rcases three with h3|h3
    · refine ⟨6*x-3, 2, 3, by decide, by omega, ?_, ?_⟩
      · exact scale h2 3 (by omega)
      · exact scale h3 2 (by omega)
    rcases four with h4|h4
    · refine ⟨4*x-2, 2, 4, by decide, by omega, ?_, ?_⟩
      · exact scale h2 2 (by omega)
      · exact scale h4 1 (by omega)
    rcases six with h6|h6
    case inr =>
      refine ⟨6*x+1, 6, 3, by decide, by omega, ?_, ?_⟩
      · exact scale h6 1 (by omega)
      · exact scale h3 2 (by omega)
    -- The remaining signs at 2,3,4,6 are -, +, +, -.
    rcases res with hx|hx
    · refine ⟨(12*x-2)/5, 6, 4, by decide, by omega, ?_, ?_⟩
      · exact cancel h6 (unit 6 (by decide)) (by decide : 5 ∣ 165) 2 (by omega)
      · exact cancel h4 (unit 4 (by decide)) (by decide : 5 ∣ 165) 3 (by omega)
    rcases five with h5|h5
    · refine ⟨(10*x-5)/3, 2, 5, by decide, by omega, ?_, ?_⟩
      · exact cancel h2 (unit 2 (by decide)) (by decide : 3 ∣ 165) 5 (by omega)
      · exact cancel h5 (unit 5 (by decide)) (by decide : 3 ∣ 165) 2 (by omega)
    · refine ⟨(30*x-5)/11, 6, 5, by decide, by omega, ?_, ?_⟩
      · exact cancel h6 (unit 6 (by decide)) (by decide : 11 ∣ 165) 5 (by omega)
      · exact cancel h5 (unit 5 (by decide)) (by decide : 11 ∣ 165) 6 (by omega)
  · rcases three with h3|h3
    case inr =>
      refine ⟨6*x+2, 3, 2, by decide, by omega, ?_, ?_⟩
      · exact scale h3 2 (by omega)
      · exact scale h2 3 (by omega)
    rcases four with h4|h4
    case inr =>
      refine ⟨4*x+1, 4, 2, by decide, by omega, ?_, ?_⟩
      · exact scale h4 1 (by omega)
      · exact scale h2 2 (by omega)
    rcases six with h6|h6
    · refine ⟨6*x-2, 3, 6, by decide, by omega, ?_, ?_⟩
      · exact scale h3 2 (by omega)
      · exact scale h6 1 (by omega)
    -- The remaining signs at 2,3,4,6 are +, -, -, +.
    rcases res with hx|hx
    case inr =>
      refine ⟨(12*x-3)/5, 4, 6, by decide, by omega, ?_, ?_⟩
      · exact cancel h4 (unit 4 (by decide)) (by decide : 5 ∣ 165) 3 (by omega)
      · exact cancel h6 (unit 6 (by decide)) (by decide : 5 ∣ 165) 2 (by omega)
    rcases five with h5|h5
    · refine ⟨(30*x-6)/11, 5, 6, by decide, by omega, ?_, ?_⟩
      · exact cancel h5 (unit 5 (by decide)) (by decide : 11 ∣ 165) 6 (by omega)
      · exact cancel h6 (unit 6 (by decide)) (by decide : 11 ∣ 165) 5 (by omega)
    · refine ⟨(10*x+2)/3, 5, 2, by decide, by omega, ?_, ?_⟩
      · exact cancel h5 (unit 5 (by decide)) (by decide : 3 ∣ 165) 2 (by omega)
      · exact cancel h2 (unit 2 (by decide)) (by decide : 3 ∣ 165) 5 (by omega)

/-- A marked position has a divisor in a specified family, additionally
coprime to 165 so that division by 3, 5 or 11 is harmless. -/
def Marked (P : ℕ → Prop) (n : ℕ) : Prop :=
  ∃ d, P d ∧ d.Coprime 165 ∧ d ∣ n

/-- The same family of divisors is retained at both ends of the pair. -/
theorem marked_pair {P : ℕ → Prop} (res : x % 165 = 31 ∨ x % 165 = 134)
    (blocked : ∀ i, Index i → Marked P (i*x-1) ∨ Marked P (i*x+1)) :
    ∃ n, (2*x ≤ n ∧ n+1 ≤ 6*x+3) ∧ Marked P n ∧ Marked P (n+1) := by
  have exists_d (i : ℕ) : ∃ d, Index i →
      P d ∧ d.Coprime 165 ∧ (d ∣ i*x-1 ∨ d ∣ i*x+1) := by
    by_cases hi : Index i
    · rcases blocked i hi with ⟨d, hd, c, h⟩|⟨d, hd, c, h⟩
      · exact ⟨d, fun _ => ⟨hd, c, Or.inl h⟩⟩
      · exact ⟨d, fun _ => ⟨hd, c, Or.inr h⟩⟩
    · exact ⟨1, fun h => False.elim (hi h)⟩
  let f : ℕ → ℕ := fun i => Classical.choose (exists_d i)
  have hf (i : ℕ) (hi : Index i) :
      P (f i) ∧ (f i).Coprime 165 ∧ (f i ∣ i*x-1 ∨ f i ∣ i*x+1) :=
    Classical.choose_spec (exists_d i) hi
  obtain ⟨n, i, j, ⟨hi, hj, _⟩, bounds, a, b⟩ :=
    pair res f (fun i hi => (hf i hi).2.1) (fun i hi => (hf i hi).2.2)
  exact ⟨n, bounds, ⟨f i, (hf i hi).1, (hf i hi).2.1, a⟩,
    ⟨f j, (hf j hj).1, (hf j hj).2.1, b⟩⟩

/-- A power of positive exponent, with its full value above the threshold. -/
def PowerAbove (Y d : ℕ) : Prop :=
  Y < d ∧ ∃ p e : ℕ, p.Prime ∧ d = p^(e+1)

/-- Only the three exceptional prime bases 3, 5 and 11 are excluded. -/
def Large (Y n : ℕ) : Prop :=
  ∃ p e : ℕ, p.Prime ∧ p ≠ 3 ∧ p ≠ 5 ∧ p ≠ 11 ∧ Y < p^(e+1) ∧ p^(e+1) ∣ n

variable {Y l r : ℕ}

theorem large_iff : Large Y n ↔ Marked (PowerAbove Y) n := by
  constructor
  · rintro ⟨p, e, hp, ne3, ne5, ne11, big, h⟩
    have unit : p.Coprime 165 := by
      apply hp.coprime_iff_not_dvd.mpr
      intro bad
      rcases hp.dvd_mul.mp (show p ∣ 11*(3*5) from bad) with eleven|rest
      · exact ne11 (((Nat.dvd_prime (by decide : Nat.Prime 11)).mp eleven).resolve_left hp.ne_one)
      rcases hp.dvd_mul.mp rest with three|five
      · exact ne3 (((Nat.dvd_prime (by decide : Nat.Prime 3)).mp three).resolve_left hp.ne_one)
      · exact ne5 (((Nat.dvd_prime (by decide : Nat.Prime 5)).mp five).resolve_left hp.ne_one)
    exact ⟨p^(e+1), ⟨big, p, e, hp, rfl⟩, unit.pow_left _, h⟩
  · rintro ⟨d, ⟨big, p, e, hp, rfl⟩, unit, h⟩
    have notdvd := hp.coprime_iff_not_dvd.mp
      (unit.of_dvd_left (dvd_pow_self p (Nat.succ_ne_zero e)))
    exact ⟨p, e, hp, fun eq => notdvd (by rw [eq]; decide),
      fun eq => notdvd (by rw [eq]; decide), fun eq => notdvd (by rw [eq]; decide), big, h⟩

theorem large_pair (res : x % 165 = 31 ∨ x % 165 = 134)
    (blocked : ∀ i, Index i → Large Y (i*x-1) ∨ Large Y (i*x+1)) :
    ∃ n, (2*x ≤ n ∧ n+1 ≤ 6*x+3) ∧ Large Y n ∧ Large Y (n+1) := by
  simp only [large_iff] at blocked ⊢
  exact marked_pair res blocked

/-- Universal interval contrapositive. The two immediate neighbors of
at least one of the five centers are clear of these large powers. -/
theorem free_center (safe : ∀ n, l ≤ n → n+1 ≤ r → Large Y n → ¬Large Y (n+1))
    (res : x % 165 = 31 ∨ x % 165 = 134) (lo : l ≤ 2*x) (hi : 6*x+3 ≤ r) :
    ∃ i, Index i ∧ ¬Large Y (i*x-1) ∧ ¬Large Y (i*x+1) := by
  by_contra none
  have blocked (i : ℕ) (h : Index i) : Large Y (i*x-1) ∨ Large Y (i*x+1) := by
    by_cases left : Large Y (i*x-1)
    · exact Or.inl left
    by_cases right : Large Y (i*x+1)
    · exact Or.inr right
    exact False.elim (none ⟨i, h, left, right⟩)
  obtain ⟨n, ⟨lower, upper⟩, a, b⟩ := large_pair res blocked
  exact safe n (lo.trans lower) (upper.trans hi) a b

#print axioms pair
#print axioms marked_pair
#print axioms large_iff
#print axioms large_pair
#print axioms free_center

end Gap287.FiveCenters
