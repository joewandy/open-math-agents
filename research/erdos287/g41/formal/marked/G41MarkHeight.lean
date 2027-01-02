import G41MarkIntervals

/-! One logarithmic scale suffices at the base and at both transformed ends. -/
noncomputable section
namespace Gap287.G41.Marked
open Finset Real Setup Length
set_option maxHeartbeats 1900000

structure Height (k : ℕ) (u : ℝ) : Prop where
  kp : (2:ℝ) ≤ k
  vp : 1 ≤ u
  guard : 6000*4083*(k:ℝ)^2 < log u

variable {k i M : ℕ} {u : ℝ} {b : Forms}
variable (h : Height k u)
include h

theorem Height.large : 100000 < u^(0.005:ℝ) := by
  have up := zero_lt_one.trans_le h.vp
  rw [← log_lt_log_iff (by norm_num) (rpow_pos_of_pos up _),log_rpow up]
  nlinarith only [h.guard,h.kp,log_le_self (by norm_num : (0:ℝ) ≤ 100000)]

theorem Height.pay : 100000*(u^(0.005:ℝ))^2 < u^(0.1:ℝ) := by
  have up := zero_lt_one.trans_le h.vp
  rw [← log_lt_log_iff (by positivity) (rpow_pos_of_pos up _),
    log_mul (by norm_num) (by positivity),log_pow,log_rpow up,log_rpow up]
  push_cast
  nlinarith only [h.guard,h.kp,log_le_self (by norm_num : (0:ℝ) ≤ 100000)]

theorem Height.small : 100000*u^(0.1:ℝ) < u := by
  have up := zero_lt_one.trans_le h.vp
  rw [← log_lt_log_iff (by positivity) up,log_mul (by norm_num) (by positivity),log_rpow up]
  nlinarith only [h.guard,h.kp,log_le_self (by norm_num : (0:ℝ) ≤ 100000)]

theorem Height.loss : (2:ℝ)^(4*k+3) < u^(0.005:ℝ) := by
  have up := zero_lt_one.trans_le h.vp
  rw [← log_lt_log_iff (by positivity) (rpow_pos_of_pos up _),log_pow,log_rpow up]
  push_cast
  nlinarith only [h.guard,h.kp,mul_le_mul_of_nonneg_left log_two_lt_d9.le
    (show 0 ≤ 4*(k:ℝ)+3 by positivity)]

omit h

variable (b : Forms) (big : Family.threshold (Family.exponent 4083 4079) ≤ M)
include big

theorem baseHeight : Height b.k (V b M) :=
  ⟨by exact_mod_cast b.kLower,by linarith only [Rounding.large b big], workingLog b big⟩

theorem endHeight (hi : i ∈ range b.k) {c : ℝ} (l : 1 ≤ c) (u : c ≤ 3) :
    Height b.k (log (x b M i c)) := by
  have xp := endpoint b (show 0 < M by have := Forms.large big;omega)
  have le : V b M ≤ log (x b M i c) := log_le_log xp (endpointBounds b big hi l u).1
  have v := baseHeight b big
  exact ⟨v.kp, v.vp.trans le, v.guard.trans_le (log_le_log (logPower b big) le)⟩

#print axioms Height.large
#print axioms Height.pay
#print axioms Height.small
#print axioms Height.loss
#print axioms baseHeight
#print axioms endHeight
end Gap287.G41.Marked
