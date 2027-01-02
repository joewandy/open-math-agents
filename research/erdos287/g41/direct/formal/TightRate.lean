import G41Rate

/-! A tighter version of the original harmonic rate. Powers of two
reduce both logarithmic estimates to rational arguments near one. -/
noncomputable section
namespace Gap287.G41.Direct
open Real Rate
set_option maxHeartbeats 3000000

theorem group_log {n : ℕ} (size : n = 11 * 2^4079) :
    2829.74524 < log (n : ℝ) ∧ log (n : ℝ) < 2829.74525 := by
  let x : ℝ := 11^37 / 2^128
  have h : 0 < x := by unfold x; positivity
  have lo := one_sub_inv_le_log_of_pos h
  have hi := log_le_sub_one_of_pos h
  unfold x at lo hi
  rw [log_div (by positivity) (by positivity), log_pow, log_pow] at lo hi
  rw [size, Nat.cast_mul, Nat.cast_pow, log_mul (by positivity) (by positivity), log_pow]
  push_cast at lo hi ⊢
  constructor <;> linarith only [lo, hi, log_two_gt_d9, log_two_lt_d9]

private theorem ratio_log (q : ℝ)
    (lo : 0.000000002250396 ≤ q) (hi : q ≤ 0.000000002250397) :
    -19.912161 < log q ∧ log q < -19.912158 := by
  have pos : 0 < q := by linarith only [lo]
  have l := one_sub_inv_le_log_of_pos (show 0 < (0.000000002250396:ℝ)^11 * 2^316 by positivity)
  have h := log_le_sub_one_of_pos (show 0 < (0.000000002250397:ℝ)^11 * 2^316 by positivity)
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow] at l h
  push_cast at l h
  rw [show (2:ℝ)^316 = (2^158)^2 from pow_mul (2:ℝ) 158 2] at l h
  constructor
  · apply lt_of_lt_of_le _ (log_le_log (by norm_num) lo)
    linarith only [l, log_two_lt_d9]
  · apply lt_of_le_of_lt (log_le_log pos hi)
    linarith only [h, log_two_gt_d9]

variable {k V w w' I J : ℝ}

private theorem marked_bounds (a : Harmonic k V w w' I J)
    (kp : 10^60 ≤ k) (lo : 2829.74524 < log k) (hi : log k < 2829.74525) :
    log k - 19.912162 ≤ J / (w' * height k V) ∧
    J / (w' * height k V) ≤ log k - 19.912157 := by
  have k0 : 0 < k := by linarith only [kp]
  have vp := a.vp
  have lk : 0 < log k - 19 := by linarith only [lo]
  have hp : 0 < w' * height k V := mul_pos a.wp' (by unfold height; positivity)
  let q := 1/k + (log k - 19)/(10^14*0.01249)
  have positive : 0 < q := by unfold q; positivity
  have x : 1 + cut V / height k V = k*q := by
    unfold q cut height
    field_simp
  have small : 1/k ≤ 1 / 10^60 := by
    rw [div_le_iff₀ k0]
    linarith only [kp]
  have ql : 0.000000002250396 ≤ q := by
    unfold q
    linarith only [lo, show 0 < 1/k by positivity]
  have qh : q ≤ 0.000000002250397 := by
    unfold q
    linarith only [hi, small]
  obtain ⟨l, h⟩ := ratio_log q ql qh
  have mark := a.marked
  rw [x, log_mul k0.ne' positive.ne'] at mark
  obtain ⟨bottom, top⟩ := abs_le.mp mark
  rw [le_div_iff₀ hp, div_le_iff₀ hp]
  constructor
  · linarith only [bottom, a.error, hp, mul_lt_mul_of_pos_left l hp]
  · linarith only [top, a.error, hp, mul_lt_mul_of_pos_left h hp]

private theorem enclose {l i j r : ℝ}
    (lo : 2829.74524 < l) (hi : l < 2829.74525)
    (ii : 0.9999999999 ≤ i) (ij : i ≤ 1.0000000001)
    (jl : l - 19.912162 ≤ j) (jh : j ≤ l - 19.912157)
    (ro : 0.9999999999 ≤ r) (rh : r ≤ 1) :
    35.0834257 < 0.01249*r*j^2/((l-19)*i) ∧
    0.01249*r*j^2/((l-19)*i) < 35.0834264 := by
  have ip : 0 < i := by linarith only [ii]
  have xp : 0 < l-19 := by linarith only [lo]
  have al : 2829.74524-19.912162 ≤ j := by linarith only [lo,jl]
  have ah : j ≤ 2829.74525-19.912157 := by linarith only [hi,jh]
  have jp : (0:ℝ) ≤ 2829.74524-19.912162 := by norm_num
  have il : (2829.74524-19)*0.9999999999 ≤ (l-19)*i := by gcongr
  have ih : (l-19)*i ≤ (2829.74525-19)*1.0000000001 := by gcongr
  have vl : 0.01249*0.9999999999*(2829.74524-19.912162)^2 ≤ 0.01249*r*j^2 := by gcongr
  have vh : 0.01249*r*j^2 ≤ 0.01249*1*(2829.74525-19.912157)^2 := by gcongr
  rw [lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor
  · linarith only [vl, ih]
  · linarith only [vh, il]

theorem tight_rate {n : ℕ} (size : n = 11 * 2^4079) (a : Harmonic (n:ℝ) V w w' I J) :
    35.0834257 < n * intensity V w I J ∧ n * intensity V w I J < 35.0834264 := by
  obtain ⟨lo, hi, kp⟩ := logs size
  obtain ⟨l,h⟩ := group_log size
  obtain ⟨ii, ij, _, _, ro, rh⟩ := ratios a kp lo hi
  obtain ⟨jl, jh⟩ := marked_bounds a kp l h
  rw [exactRate a kp lo]
  exact enclose l h ii ij jl jh ro rh

#print axioms group_log
#print axioms tight_rate
end Gap287.G41.Direct
