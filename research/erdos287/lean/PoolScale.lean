import PoolWindow
import Binomial

/-! The elementary LCM estimate leaves an exponential number of
consecutive multipliers at this scale. -/
namespace Gap287.G23.DoublePool

def s (u : ℕ) := 13*u/2
def D (u : ℕ) := Nat.lcmUpto u
def H (u : ℕ) := D u * 2^(s u)
def exponent (u : ℕ) := (u - Nat.log 2 u - 10)/2
def width (u : ℕ) : ℕ := 2^(exponent u)
def candidate (u k : ℕ) := value (H u) k

variable {u Y : ℕ}

theorem sq_le_exp {n : ℕ} (hn : 4 ≤ n) : n^2 ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ (2:ℕ) n]
    nlinarith

theorem log_room (hu : 40 ≤ u) : Nat.log 2 u < u/4 := by
  have lt : u < (u/4)^2 := by
    have h : 10 ≤ u/4 := by omega
    have r : u < 4*(u/4)+4 := by omega
    nlinarith
  exact Nat.log_lt_of_lt_pow (by omega) (lt.trans_le (sq_le_exp (by omega)))

theorem width_le (hu : 40 ≤ u) : 2^(u/4) ≤ width u := by
  have := log_room hu
  unfold width exponent
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem step_lower (u : ℕ) : 2^(s u) ≤ H u :=
  Nat.le_mul_of_pos_left _ (Nat.lcmUpto_pos u)

theorem step_pos (u : ℕ) : 0 < H u :=
  lt_of_lt_of_le (by positivity) (step_lower _)

theorem step_upper (u : ℕ) : H u ≤ 2^(2*u+s u) := by
  have cap := Alternate.lcm_le_four_pow u
  rw [show (4:ℕ) = 2^2 by decide,← pow_mul] at cap
  rw [pow_add]
  exact Nat.mul_le_mul_right _ cap

theorem room (hu : 40 ≤ u) :
    420*u*(width u*H u)^2 ≤ 2^(18*u) := by
  have log := log_room hu
  have le : u ≤ 2^(Nat.log 2 u + 1) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) u).le
  have bound : 9+(Nat.log 2 u+1)+(exponent u+(2*u+s u))*2 ≤ 18*u := by
    unfold exponent s
    omega
  calc
    _ ≤ (2^9 * 2^(Nat.log 2 u + 1)) * (2^(exponent u)*2^(2*u+s u))^2 :=
      Nat.mul_le_mul (Nat.mul_le_mul (by decide) le)
        (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (step_upper u)) 2)
    _ ≤ 2^(18*u) := by
      rw [← pow_add,← pow_add,← pow_mul,← pow_add]
      exact Nat.pow_le_pow_right (by decide) bound

theorem scale_gap (lo : 2^(18*u) ≤ Y) : u < Y :=
  (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega : u ≤ 18*u))).trans_le lo

#print axioms sq_le_exp
#print axioms log_room
#print axioms width_le
#print axioms step_lower
#print axioms step_pos
#print axioms step_upper
#print axioms room
#print axioms scale_gap
end Gap287.G23.DoublePool
