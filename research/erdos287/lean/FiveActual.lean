import FiveTolerance

/-! Pass from a genuine prime power and the two inequalities on K to
the abstract level. The multiplier and row-prime bounds follow here. -/

noncomputable section
namespace Gap287.G23.Five
open Finset FiveCenters
open scoped Classical
open Real

def length (N p e : ℕ) : ℝ := N/((p^(e+1):ℕ):ℝ)

structure Actual (N p e : ℕ) (u : ℝ) : Prop where
  scale : Scale (log N) u
  prime : p.Prime
  active : cutoff (log N) u ≤ length N p e
  small : length N p e < (N:ℝ)^(0.333:ℝ)
  digits : length N p e < (p:ℝ)^17

namespace Actual

variable {N p e : ℕ} {u : ℝ} (h : Actual N p e u)
include h

theorem room : 2*cutoff (log N) u ≤ ((p^(e+1):ℕ):ℝ) := by
  let K := length N p e
  have two : 2 ≤ K := h.scale.threshold.trans h.active
  have kp : 0 < K := by linarith
  have dp : 0 < ((p^(e+1):ℕ):ℝ) := Nat.cast_pos.mpr (pow_pos h.prime.pos _)
  have mul : K*((p^(e+1):ℕ):ℝ) = N := div_mul_cancel₀ _ dp.ne'
  have np : (1:ℝ) ≤ N := by
    have gt : (0:ℝ) < N := mul ▸ mul_pos kp dp
    exact_mod_cast (show 1 ≤ N from Nat.cast_pos.mp gt)
  have cube : K^3 ≤ N := by
    calc
      _ ≤ ((N:ℝ)^(0.333:ℝ))^3 := pow_le_pow_left₀ kp.le h.small.le _
      _ = (N:ℝ)^((0.333:ℝ)*(↑(3:ℕ):ℝ)) :=
        (rpow_mul_natCast (Nat.cast_nonneg _) _ _).symm
      _ ≤ (N:ℝ)^(1:ℝ) := rpow_le_rpow_of_exponent_le np (by norm_num)
      _ = _ := rpow_one _
  have sq : K^2 ≤ ((p^(e+1):ℕ):ℝ) := by
    apply le_of_mul_le_mul_left _ kp
    rw [mul]
    rw [← pow_succ']
    exact cube
  have low : 2 * K ≤ K^2 := by nlinarith only [two]
  exact (mul_le_mul_of_nonneg_left h.active (by norm_num : (0:ℝ) ≤ 2)).trans (low.trans sq)

def level : Level where
  N := N
  p := p
  d := p^(e+1)
  e := e
  u := u
  L := log N
  x := width (log N) u
  A := cutoff (log N) u
  prime := h.prime
  power := rfl
  one := h.scale.min
  log_one := h.scale.one
  size := h.scale.width_one
  threshold := rfl
  long := h.active
  room := h.room
  field := h.scale.prime_room ((h.scale.lead.trans h.active).trans_lt h.digits)
  rows := h.scale.row_room

theorem log_p : log p ≤ log N := by
  have main : (1:ℝ) ≤ length N p e :=
    le_trans (by norm_num) (h.scale.threshold.trans h.active)
  have dp := pow_pos h.prime.pos (e+1)
  have top := (le_div_iff₀ (Nat.cast_pos.mpr dp : (0:ℝ) < ((p^(e+1):ℕ):ℝ))).mp main
  rw [one_mul] at top
  have no := Nat.le_of_dvd dp (dvd_pow_self p (Nat.succ_ne_zero e))
  exact log_le_log (Nat.cast_pos.mpr h.prime.pos) ((Nat.cast_le.mpr no).trans top)

end Actual

end Gap287.G23.Five
end
