import RenewCross
import CapScale

/-!
One pair of consecutive multiples covers a full dyadic interval.
The multipliers may be adjacent in either order.
-/

namespace Gap287.G23.DoubleStep

variable {u Y p a b q z D : ℕ}

/-- Use the exact quotient to locate the adjacent multiples. -/
theorem pair (hp : 0 < p) (div : b ∣ p^2 - 1)
    (adj : b = a+1 ∨ b+1 = a) (eq : q = 1 + a*((p^2-1)/b)) :
    ∃ z : ℕ, (a*p^2 = z ∧ b*q = z+1) ∨ (a*p^2 = z+1 ∧ b*q = z) := by
  have h : b*q = b + a*(p^2-1) := by
    rw [eq, Nat.mul_add, Nat.mul_one, mul_left_comm b a, Nat.mul_div_cancel' div]
  have reconstruct : a*(p^2-1) + a = a*p^2 := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.pow_pos hp)]
  rcases adj with h₁ | h₂
  · exact ⟨a*p^2, Or.inl ⟨rfl, by omega⟩⟩
  · exact ⟨b*q, Or.inr ⟨by omega, rfl⟩⟩

/-- Even in the case b = a+1 the second prime exceeds the shared cap
whenever the first does. -/
theorem compare (hp : 2 ≤ p) (ha : 2 ≤ a) (bp : 0 < b) (hb : b ≤ a+1)
    (gap : a*p^2 ≤ b*q+1) : p ≤ q := by
  by_contra! h
  have bound : b*p < a*p^2 := by
    calc
      b*p < 2*a*p := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      _ = a*(2*p) := by ring
      _ ≤ a*p^2 := by
        rw [sq]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hp)
  have bq := Nat.mul_lt_mul_of_pos_left h bp
  omega

/-- The extra four places in the cap pay for replacing the larger
cofactor by the smaller one and for the possible one-site shift. -/
theorem second_room (upper : Y ≤ u*p^2) (left : 3*u ≤ 4*a)
    (bp : 0 < b) (hb : b ≤ a+1) (gap : a*p^2 ≤ b*q+1)
    (bigq : 2*u+4 < q) : 2*Y < (2*u+4+1)*q := by
  have cost : 2*u*b ≤ (2*u+3)*a := by
    have h := Nat.mul_le_mul_left (2*u) hb
    rw [Nat.mul_add, Nat.mul_one] at h
    rw [Nat.add_mul]
    omega
  apply Nat.lt_of_mul_lt_mul_left (a := b)
  calc
    b*(2*Y) ≤ b*(2*(u*p^2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ upper)
    _ = (2*u*b)*p^2 := by ring
    _ ≤ ((2*u+3)*a)*p^2 := Nat.mul_le_mul_right _ cost
    _ = (2*u+3)*(a*p^2) := Nat.mul_assoc ..
    _ ≤ (2*u+3)*(b*q+1) := Nat.mul_le_mul_left _ gap
    _ < (2*u+4+1)*(b*q) := by
      have qb := Nat.le_mul_of_pos_left q bp
      rw [Nat.mul_add, Nat.mul_one, show 2*u+4+1 = 2*u+3+2 by omega, Nat.add_mul (2*u+3) 2]
      omega
    _ = b*((2*u+4+1)*q) := by ring

/-- The lower endpoint of the pair lies below Y. The harmonic window
from that endpoint reaches 2Y, even for the lower sign. -/
theorem window (hy : 0 < Y) (upper : Y ≤ u*p^2) (lower : 10*u*p^2 ≤ 11*Y)
    (left : 3*u ≤ 4*a) (right : 10*a ≤ 9*u)
    (lo : z ≤ a*p^2) (hi : a*p^2 ≤ z+1) :
    z < Y ∧ 2*Y ≤ 2718*(z+1)/1000 := by
  have hl := Nat.mul_le_mul_right (p^2) left
  have hr := Nat.mul_le_mul_right (p^2) right
  rw [Nat.mul_assoc, Nat.mul_assoc] at hl hr
  rw [Nat.mul_assoc] at lower
  omega

/-- A supplied common denominator also suffices, with no requirement
to use the uniform exponential threshold. -/
theorem step_cap (hu : 100 ≤ u) (hy : 0 < Y) (hp : p.Prime)
    (cap : RenewRow.Cap (2*u+4) D) (big : (2*u+4)*D < p)
    (upper : Y ≤ u*p^2) (lower : 10*u*p^2 ≤ 11*Y)
    (div : b ∣ p^2 - 1) (left : 3*u ≤ 4*a) (right : 10*a ≤ 9*u)
    (adj : b = a+1 ∨ b+1 = a) (eq : q = 1 + a*((p^2-1)/b)) (hq : q.Prime) :
    Jump.Range (Y+1) (2*Y) := by
  obtain ⟨z, link⟩ := pair hp.pos div adj eq
  have gap : a*p^2 ≤ b*q+1 := by omega
  have bp : 0 < b := by omega
  have hb : b ≤ a+1 := by omega
  have pq := compare hp.two_le (show 2 ≤ a by omega) bp hb gap
  have large := big.trans_le pq
  have bigq : 2*u+4 < q := (Nat.le_mul_of_pos_right _ cap.pos).trans_lt large
  have room := second_room upper left bp hb gap bigq
  have first : 2*Y < (2*u+4+1)*p^2 := by
    have pos : 0 < p^2 := Nat.pow_pos hp.pos
    calc
      2*Y ≤ 2*u*p^2 := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ upper
      _ < (2*u+4+1)*p^2 := Nat.mul_lt_mul_of_pos_right (by omega) pos
  obtain ⟨start, reach⟩ := window (z := z) hy upper lower left right (by omega) (by omega)
  have r := RenewRow.interval_common (a := a) (b := b) (z := z) (g := 2)
    cap hp hq (by decide) big large link reach first room
  intro M lo hi
  exact r M (by omega) hi

/-- Direct numerical interface. The divisibility need only hold for
the chosen cofactor. -/
theorem step_div (hu : 100 ≤ u) (hy : 0 < Y) (hp : p.Prime)
    (big : 2 ^ (3 * (2*u+4)) < p)
    (upper : Y ≤ u*p^2) (lower : 10*u*p^2 ≤ 11*Y)
    (div : b ∣ p^2 - 1) (left : 3*u ≤ 4*a) (right : 10*a ≤ 9*u)
    (adj : b = a+1 ∨ b+1 = a) (eq : q = 1 + a*((p^2-1)/b)) (hq : q.Prime) :
    Jump.Range (Y+1) (2*Y) := by
  obtain ⟨D, cap, bound⟩ := CapScale.uniform (2*u+4) (by omega)
  exact step_cap hu hy hp cap (bound.trans big) upper lower div left right adj eq hq

/-- A single congruence on p supplies the chosen divisor for either sign. -/
theorem step (hu : 100 ≤ u) (hy : 0 < Y) (hp : p.Prime)
    (big : 2 ^ (3 * (2*u+4)) < p)
    (upper : Y ≤ u*p^2) (lower : 10*u*p^2 ≤ 11*Y)
    (lc : Nat.lcmUpto u ∣ p-1) (left : 3*u ≤ 4*a) (right : 10*a ≤ 9*u)
    (adj : b = a+1 ∨ b+1 = a) (eq : q = 1 + a*((p^2-1)/b)) (hq : q.Prime) :
    Jump.Range (Y+1) (2*Y) := by
  have dv := (CapScale.valid u).clears b (by omega) (by omega)
  exact step_div hu hy hp big upper lower
    (dv.trans (lc.trans (Nat.sub_one_dvd_pow_sub_one p 2))) left right adj eq hq

/-- Different steps may use different parameters and different certificates.
The empty chain has the empty target interval. -/
theorem iterate {Y n : ℕ}
    (steps : ∀ i < n, Jump.Range (2^i*Y+1) (2*(2^i*Y))) :
    Jump.Range (Y+1) (2^n*Y) := by
  induction n with
  | zero =>
    intro M lo hi
    rw [pow_zero, one_mul] at hi
    omega
  | succ n ih =>
    have first := ih fun i lt => steps i (lt.trans (Nat.lt_succ_self _))
    rw [pow_succ', Nat.mul_assoc]
    exact Jump.Range.join first (steps n (Nat.lt_succ_self _)) le_rfl

/-- Attach the dyadic chain to an existing checked interval ending at Y. -/
theorem iterate_from {L Y n : ℕ} (init : Jump.Range L Y)
    (steps : ∀ i < n, Jump.Range (2^i*Y+1) (2*(2^i*Y))) :
    Jump.Range L (2^n*Y) :=
  Jump.Range.join init (iterate steps) le_rfl

#print axioms pair
#print axioms compare
#print axioms second_room
#print axioms window
#print axioms step_cap
#print axioms step_div
#print axioms step
#print axioms iterate
#print axioms iterate_from

end Gap287.G23.DoubleStep
