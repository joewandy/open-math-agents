import DoublePool
import DoubleStep
import CubicPrime

/-! From one member of the arithmetic pool to an actual doubled interval.
The size and divisibility statements require no primality hypothesis. -/

namespace Gap287.G23.DoubleLink

open DoublePool

set_option exponentiation.threshold 2048

variable {Y u p a b q L M n : ℕ}

/-- The common power of two survives the division by the cofactor. -/
theorem transfer {e : ℕ} (bp : 0 < b) (h : b * 2^e ∣ p-1)
    (eq : q = 1 + a*((p^2-1)/b)) :
    b ∣ p^2-1 ∧ 2^e ∣ p-1 ∧ 2^e ∣ q-1 := by
  have both := h.trans (Nat.sub_one_dvd_pow_sub_one p 2)
  refine ⟨(dvd_mul_right b _).trans both, (dvd_mul_left _ b).trans h, ?_⟩
  obtain ⟨k, hk⟩ := both
  rw [eq, Nat.add_sub_cancel_left, hk, Nat.mul_assoc b, Nat.mul_div_cancel_left _ bp]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ k) a

/-- A uniform upper bound on the second candidate, allowing either sign. -/
theorem cubic (hu : 100 ≤ u) (hi : Y < 2^(18*(u+1))) (upper : 10*u*p^2 ≤ 11*Y)
    (hp : 0 < p) (bp : 0 < b) (size : a+1 ≤ 2*b) (gap : b*q ≤ a*p^2+1) :
    q < 2^(3*s u) := by
  have pq : q ≤ 2*p^2 := by
    apply Nat.le_of_mul_le_mul_left _ bp
    calc
      b*q ≤ a*p^2+1 := gap
      _ ≤ a*p^2+p^2 := Nat.add_le_add_left (Nat.pow_pos hp) _
      _ = (a+1)*p^2 := by ring
      _ ≤ (2*b)*p^2 := Nat.mul_le_mul_right _ size
      _ = b*(2*p^2) := by ring
  have base : p^2 ≤ Y := Nat.le_of_mul_le_mul_left
    ((Nat.mul_le_mul_right _ (by omega : 11 ≤ 10*u)).trans upper) (by decide)
  have index : 18*(u+1)+1 ≤ 3*s u := by unfold s; omega
  calc
    q ≤ 2*Y := pq.trans (Nat.mul_le_mul_left _ base)
    _ < 2^(18*(u+1)+1) := by
      rw [pow_succ']
      exact Nat.mul_lt_mul_of_pos_left hi (by decide)
    _ ≤ 2^(3*s u) := Nat.pow_le_pow_right (by decide) index

/-- Arithmetic facts needed for both primality certificates and the doubling step. -/
structure Bounds (Y u p b q : ℕ) : Prop where
  good : Good Y u p
  exponent : 0 < s u
  p_gt : 1 < p
  q_gt : 1 < q
  both : b * 2^(s u) ∣ p-1
  divisor : b ∣ p^2-1
  p_dvd : 2^(s u) ∣ p-1
  p_small : p < 2^(2*s u)
  q_dvd : 2^(s u) ∣ q-1
  q_small : q < 2^(3*s u)

theorem bounds (hu : 100 ≤ u) (lo : 2^(18*u) ≤ Y) (hi : Y < 2^(18*(u+1)))
    (mem : p ∈ pool Y u) (left : 3*u ≤ 4*a) (right : 10*a ≤ 9*u)
    (adj : b = a+1 ∨ b+1 = a) (eq : q = 1 + a*((p^2-1)/b)) :
    Bounds Y u p b q := by
  obtain ⟨⟨k, hk⟩, good⟩ := (pool_iff (by omega) lo hi p).mp mem
  have bp : 0 < b := by omega
  have both : b * 2^(s u) ∣ p-1 := by
    rw [hk]
    exact candidate_clears bp (by omega) k
  obtain ⟨div, pd, qd⟩ := transfer bp both eq
  have hp : 1 < p := lt_of_le_of_lt (Nat.pow_pos (by decide)) good.big
  obtain ⟨z, link⟩ := DoubleStep.pair (by omega : 0 < p) div adj eq
  have pq := DoubleStep.compare (p := p) (a := a) (q := q) (by omega) (by omega)
    bp (by omega) (by omega)
  exact ⟨good, by unfold s; omega, hp, hp.trans_le pq, both, div, pd,
    good.small, qd, cubic (a := a) hu hi good.upper (by omega) bp (by omega) (by omega)⟩

/-- A successful prime pair in the pool covers the full target interval. -/
theorem step (hu : 100 ≤ u) (lo : 2^(18*u) ≤ Y) (hi : Y < 2^(18*(u+1)))
    (mem : p ∈ pool Y u) (left : 3*u ≤ 4*a) (right : 10*a ≤ 9*u)
    (adj : b = a+1 ∨ b+1 = a) (eq : q = 1 + a*((p^2-1)/b))
    (hp : p.Prime) (hq : q.Prime) : Jump.Range (Y+1) (2*Y) := by
  have c := bounds hu lo hi mem left right adj eq
  exact DoubleStep.step_div hu (lt_of_le_of_lt (Nat.zero_le _) (scale_gap lo))
    hp c.good.big c.good.lower c.good.upper c.divisor left right adj eq hq

/-- Only two modular powers and one discriminant gap remain to be certified.
The first candidate is in the square range and needs no gap check. -/
theorem primes {x y z : ℕ} (c : Bounds Y u p b q)
    (px : CubicPrime.mp p x ((p-1)/2) = p-1)
    (qy : CubicPrime.mp q y ((q-1)/2) = q-1)
    (gap : CubicPrime.gap (((q-1) / 2^(s u)) % 2^(s u))
      (((q-1) / 2^(s u)) / 2^(s u)) z = true) : p.Prime ∧ q.Prime := by
  rw [CubicPrime.mp_spec c.p_gt] at px
  rw [CubicPrime.mp_spec c.q_gt] at qy
  have small : p ≤ (2^(s u))^2 := by
    rw [← pow_mul, Nat.mul_comm (s u)]
    exact c.p_small.le
  have large : q < (2^(s u))^3 := by
    rw [← pow_mul, Nat.mul_comm (s u)]
    exact c.q_small
  exact ⟨CubicPrime.square_range c.p_gt small
    (fun _ hr hd => CubicPrime.divisor c.p_gt c.exponent c.p_dvd px hr hd),
    CubicPrime.criterion c.q_gt c.exponent c.q_dvd large gap qy⟩

theorem certified {x y z : ℕ} (hu : 100 ≤ u) (lo : 2^(18*u) ≤ Y)
    (hi : Y < 2^(18*(u+1))) (mem : p ∈ pool Y u)
    (left : 3*u ≤ 4*a) (right : 10*a ≤ 9*u) (adj : b = a+1 ∨ b+1 = a)
    (eq : q = 1 + a*((p^2-1)/b))
    (px : CubicPrime.mp p x ((p-1)/2) = p-1)
    (qy : CubicPrime.mp q y ((q-1)/2) = q-1)
    (gap : CubicPrime.gap (((q-1) / 2^(s u)) % 2^(s u))
      (((q-1) / 2^(s u)) / 2^(s u)) z = true) : Jump.Range (Y+1) (2*Y) := by
  obtain ⟨hp, hq⟩ := primes (bounds hu lo hi mem left right adj eq) px qy gap
  exact step hu lo hi mem left right adj eq hp hq

/-- The scale is selected anew at every doubling. -/
def scale (Y : ℕ) := Nat.log 2 Y / 18

theorem scale_spec (base : 2^(18*100) ≤ Y) :
    100 ≤ scale Y ∧ 2^(18*scale Y) ≤ Y ∧ Y < 2^(18*(scale Y+1)) := by
  have log := Nat.le_log_of_pow_le (by decide : 1 < 2) base
  have lower : 2^(18*40) ≤ Y :=
    (Nat.pow_le_pow_right (by decide) (by decide : 18*40 ≤ 18*100)).trans base
  exact ⟨by unfold scale; omega, (choose_scale lower).2⟩

/-- A finite search predicate requiring a prime pair in the arithmetic pool. -/
def Success (Y : ℕ) : Prop :=
  let u := scale Y
  ∃ p ∈ pool Y u, p.Prime ∧ ∃ a ∈ Finset.Icc 1 u, 3*u ≤ 4*a ∧ 10*a ≤ 9*u ∧
    ∃ b ∈ Finset.Icc 1 u, (b = a+1 ∨ b+1 = a) ∧ (1 + a*((p^2-1)/b)).Prime

theorem success_of_pair (base : 2^(18*100) ≤ Y) (mem : p ∈ pool Y (scale Y))
    (left : 3*scale Y ≤ 4*a) (right : 10*a ≤ 9*scale Y)
    (adj : b = a+1 ∨ b+1 = a) (eq : q = 1 + a*((p^2-1)/b))
    (hp : p.Prime) (hq : q.Prime) : Success Y := by
  have hu := (scale_spec base).1
  exact ⟨p, mem, hp, a, Finset.mem_Icc.mpr (by omega), left, right, b,
    Finset.mem_Icc.mpr (by omega), adj, eq ▸ hq⟩

theorem one (base : 2^(18*100) ≤ Y) (hit : Success Y) : Jump.Range (Y+1) (2*Y) := by
  obtain ⟨hu, lo, hi⟩ := scale_spec base
  obtain ⟨p, mem, hp, a, _, left, right, b, _, adj, hq⟩ := hit
  exact step hu lo hi mem left right adj rfl hp hq

/-- Any finite chain of successful searches extends an initial interval. -/
theorem iterate (init : Jump.Range L Y) (base : 2^(18*100) ≤ Y)
    (hits : ∀ i < n, Success (2^i*Y)) : Jump.Range L (2^n*Y) := by
  apply DoubleStep.iterate_from init
  intro i hi
  exact one (base.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))) (hits i hi)

/-- A target M only requires hits at dyadic endpoints strictly below M. -/
theorem through (init : Jump.Range L Y) (base : 2^(18*100) ≤ Y)
    (hits : ∀ i : ℕ, 2^i*Y < M → Success (2^i*Y)) : Jump.Range L M := by
  have pos : 0 < Y := lt_of_lt_of_le (Nat.pow_pos (by decide)) base
  have ex : ∃ n : ℕ, M ≤ 2^n*Y :=
    ⟨M, Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ pos)⟩
  have prefixHits : ∀ i < Nat.find ex, Success (2^i*Y) :=
    fun i hi => hits i (lt_of_not_ge (Nat.find_min ex hi))
  intro x lx hx
  exact iterate init base prefixHits x lx (hx.trans (Nat.find_spec ex))

/-- Conditional coverage of all maxima. Each hit remains an explicit hypothesis. -/
theorem universal (init : Jump.Range L Y) (base : 2^(18*100) ≤ Y)
    (hits : ∀ i : ℕ, Success (2^i*Y)) : ∀ M, L ≤ M → Jump.SafeAt M := by
  intro M lo
  exact through (M := M) init base (fun i _ => hits i) M lo le_rfl

#print axioms transfer
#print axioms cubic
#print axioms bounds
#print axioms step
#print axioms primes
#print axioms certified
#print axioms scale_spec
#print axioms success_of_pair
#print axioms one
#print axioms iterate
#print axioms through
#print axioms universal

end Gap287.G23.DoubleLink
