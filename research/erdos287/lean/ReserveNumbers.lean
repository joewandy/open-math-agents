import Mathlib

/-! The elementary estimates needed by the construction, isolated
from the application to the specific cutoff and logarithms. -/

noncomputable section
namespace Gap287.G23.Reserve
open Finset Real

structure Numbers (N T : ℕ) (H A : ℝ) : Prop where
  big : 10^6 ≤ H
  power : H^1000 = N
  low : H^980 ≤ T
  high : (T:ℝ) ≤ H^990
  price : 2 ≤ A
  cost : 10^6*(2*A)^16 ≤ H

namespace Numbers
variable {N T : ℕ} {H A : ℝ} (s : Numbers N T H A)
include s

theorem one : 1 ≤ H := by linarith only [s.big]
theorem hp : 0 < H := zero_lt_one.trans_le s.one
theorem ap : 0 < A := by linarith only [s.price]
theorem many : (10:ℝ) ≤ N := by
  rw [← s.power]
  exact le_trans (by linarith only [s.big] : 10 ≤ H)
    (by simpa using pow_le_pow_right₀ s.one (by decide : 1 ≤ 1000))

theorem np : (0:ℝ) < N := by linarith only [s.many]

theorem count : H^6 ≤ (⌈H^6⌉₊:ℝ) ∧ (⌈H^6⌉₊:ℝ) ≤ 2*H^6 :=
  ⟨Nat.le_ceil _,by
    have low : 1 ≤ H^6 := one_le_pow₀ s.one
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ H^6 by positivity),low]⟩

theorem period {M : ℕ} (cap : (M:ℝ) ≤ (2*A)^14) :
    (M:ℝ) ≤ H ∧ 100*(M:ℝ)*A ≤ H := by
  have a : 1 ≤ 2*A := by linarith only [s.price]
  have b : 1 ≤ (2*A)^14 := one_le_pow₀ a
  have c : 1 ≤ (2*A)^15 := one_le_pow₀ a
  have ma : M*A ≤ (2*A)^15 := by
    rw [pow_succ]
    exact mul_le_mul cap (by linarith only [s.ap]) s.ap.le (zero_le_one.trans b)
  have p := pow_le_pow_right₀ a (by decide : 15 ≤ 16)
  have z := pow_le_pow_right₀ a (by decide : 14 ≤ 16)
  constructor <;> linarith only [cap,ma,s.cost,p,z,b,c]

theorem space {m R : ℕ} (rm : (R:ℝ) ≤ 2*T)
    (size : (m:ℝ) ≤ H) :
    2*(m:ℝ)*⌈H^6⌉₊*R*H ≤ 0.1*N := by
  have hp := s.hp
  have fr := rm.trans (mul_le_mul_of_nonneg_left s.high (by norm_num))
  calc
    _ ≤ 2*H*(2*H^6)*(2*H^990)*H := by
      have h := s.count.2
      gcongr
    _ = 8*H^998 := by ring
    _ ≤ 0.1 * N := by
      rw [← s.power,show H^1000 = H^2*H^998 by ring,← mul_assoc]
      gcongr
      linarith only [pow_le_pow_left₀ (by norm_num) s.big 2]

theorem sparse : (T:ℝ)*⌈H^6⌉₊*(H+1) ≤ N/1000 := by
  have hp := s.hp
  calc
    _ ≤ H^990*(2*H^6)*(2*H) := by
      have ht := s.high
      have hm := s.count.2
      have ha : H+1 ≤ 2*H := by linarith only [s.one]
      gcongr
    _ = 4*H^997 := by ring
    _ ≤ _ := by
      rw [← s.power,le_div_iff₀ (by norm_num),show H^1000 = H^3*H^997 by ring,
        mul_right_comm]
      gcongr
      linarith only [pow_le_pow_left₀ (by norm_num) s.big 3]

#print axioms one
#print axioms hp
#print axioms ap
#print axioms many
#print axioms np
#print axioms count
#print axioms period
#print axioms space
#print axioms sparse
end Numbers
end Gap287.G23.Reserve
end
