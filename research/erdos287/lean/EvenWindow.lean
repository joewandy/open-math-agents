import EvenStack
import EvenRoots

/-! Fit all candidate cubes strictly inside the interval, with the chosen
root block starting just above 0.7 times the cube root of the row length. -/

noncomputable section
namespace Gap287.G23.EvenPower
open Finset Five LevelClear Real
open scoped Classical

def Y (N p j : ℕ) : ℝ := (N / ((p^(j+3):ℕ):ℝ))^(1/3:ℝ)
def offset (N p j : ℕ) := ⌊0.7*Y N p j⌋₊

namespace Block
variable {N p j r : ℕ} {u : ℝ} (h : Block N p j)
include h

theorem np : (0:ℝ) < N :=
  Nat.cast_pos.mpr ((pow_pos h.prime.pos _).trans_le h.room)

theorem dp : (0:ℝ) < ((p^(j+3):ℕ):ℝ) := Nat.cast_pos.mpr (pow_pos h.prime.pos _)

theorem positive : 0 < Y N p j := rpow_pos_of_pos (div_pos h.np h.dp) _

theorem cube : (Y N p j)^3 = N / ((p^(j+3):ℕ):ℝ) := by
  rw [Y,← rpow_mul_natCast (div_pos h.np h.dp).le,
    show (1/3:ℝ)*↑(3:ℕ) = 1 by norm_num,rpow_one]

theorem root_lower : (p:ℝ)^5 ≤ Y N p j := by
  apply (pow_le_pow_iff_left₀ (by positivity) h.positive.le (by decide : 3 ≠ 0)).mp
  rw [h.cube,le_div_iff₀ h.dp,mul_comm,← pow_mul]
  have hi := h.room
  rw [pow_add] at hi
  exact_mod_cast hi

theorem fit (good : Root p (offset N p j) r) :
    0.7*Y N p j < r ∧ (r:ℝ) < Y N p j := by
  have non : 0 ≤ 0.7*Y N p j := mul_nonneg (by norm_num) h.positive.le
  have wide : 10*(span p:ℝ) < 3*(p:ℝ)^5 := by exact_mod_cast span_bound h.prime
  have last : (r:ℝ) ≤ (offset N p j:ℝ)+span p := by exact_mod_cast good.2.1
  unfold offset at last
  exact ⟨(Nat.floor_lt non).mp good.1,by linarith only [last,Nat.floor_le non,wide,h.root_lower]⟩

theorem four (good : Root p (offset N p j) r) : 4 ≤ r := by
  have two : (2:ℝ) ≤ p := by exact_mod_cast h.prime.two_le
  have le := pow_le_pow_left₀ (by norm_num) two 5
  have low := (h.fit good).1
  exact_mod_cast (show (4:ℝ) ≤ r by linarith only [le,h.root_lower,low])

theorem place (s : Scale (log N) u) (good : Root p (offset N p j) r) :
    lo N u < p^(j+3)*r^3 ∧ p^(j+3)*r^3 < N := by
  obtain ⟨lo',hi⟩ := h.fit good
  have total : ((p^(j+3):ℕ):ℝ)*Y N p j^3 = N := by
    rw [h.cube,mul_div_cancel₀ _ h.dp.ne']
  have lower := mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ lo' (mul_nonneg (by norm_num) h.positive.le) (by decide : 3 ≠ 0)) h.dp
  have upper := mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ hi (Nat.cast_nonneg _) (by decide : 3 ≠ 0)) h.dp
  have third : (N:ℝ)/3 < ((p^(j+3):ℕ):ℝ)*(r:ℝ)^3 := by
    linarith only [total,lower,h.np]
  have small : 0 < 1/3-0.01/u :=
    sub_pos.mpr ((div_lt_iff₀ s.up).mpr (by linarith [s.min]))
  have first : (1/3-0.01/u)*(N:ℝ) ≤ N/3 := by
    have := mul_pos (div_pos (by norm_num : (0:ℝ) < 0.01) s.up) h.np
    linarith only [this]
  rw [total] at upper
  exact ⟨(Nat.floor_lt (mul_pos small h.np).le).mpr
    (by exact_mod_cast first.trans_lt third),by exact_mod_cast upper⟩

theorem cofactor (s : Scale (log N) u) (good : Root p (offset N p j) r) : r^3 ∣ Q N := by
  have np : (1:ℝ) ≤ N := le_trans (by norm_num) (basis s).N_big
  have big : (N:ℝ)^(0.99:ℝ) < ((p^(j+3):ℕ):ℝ) :=
    lt_of_not_ge fun le => h.high (divide_Q (pow_pos h.prime.pos _) le)
  have small : (r:ℝ)^3 ≤ (N:ℝ)^(0.01:ℝ) := by
    have top : ((p^(j+3):ℕ):ℝ)*(r:ℝ)^3 < N := by exact_mod_cast (h.place s good).2
    apply le_of_mul_le_mul_left _ (rpow_pos_of_pos h.np (0.99:ℝ))
    rw [← rpow_add h.np,show (0.99:ℝ)+0.01 = 1 by norm_num,rpow_one]
    exact (mul_le_mul_of_nonneg_right big.le (by positivity)).trans top.le
  have pos : 0 < r := lt_of_lt_of_le (by decide) (h.four good)
  apply divide_Q (pow_pos pos _)
  rw [Nat.cast_pow]
  exact small.trans (rpow_le_rpow_of_exponent_le np (by norm_num))

end Block

end Gap287.G23.EvenPower
end
