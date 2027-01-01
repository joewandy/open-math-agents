import G41DoubleCanonical

/-! Uniform first-transform separation budget. Both the price of summing
the increments and the eighth-difference scale have exponent at most
1.000001 times the first-Poisson inflation exponent. -/
noncomputable section
namespace Gap287.G41.Double
open Real
set_option maxHeartbeats 1800000

namespace Rates
variable {v M S R : ℝ}

def bits (v : ℝ) := ⌈20*v⌉₊
def flat (v : ℝ) := (discard v:ℝ) * exp (v/10^14)
def smoothScale (v : ℝ) := 40 * (1 + flat v)
def separation (v : ℝ) := 5 + 2048 * (bits v:ℝ) * flat v
def allowance (v : ℝ) := exp (1.000001 * v/10^14)
def maxScale (v S R M : ℝ) := M * (discard v:ℝ) / (S*R^2)

theorem combinedScale (v : ℝ) (sp : 0 < S) (rp : 0 < R) (mp : 0 < M) :
    height v S R M * maxScale v S R M = flat v := by
  unfold height maxScale flat
  field_simp

theorem differenceScale (v : ℝ) (sp : 0 < S) (rp : 0 < R) (mp : 0 < M) :
    40 * maxScale v S R M ≤ smoothScale v / height v S R M := by
  rw [le_div_iff₀ (heightPos v sp rp mp),mul_assoc,mul_comm (maxScale _ _ _ _),
    combinedScale v sp rp mp,smoothScale]
  linarith

theorem room (v : ℝ) : 40 ≤ smoothScale v := by
  unfold smoothScale flat
  have : 0 ≤ (discard v:ℝ) * exp (v/10^14) := by positivity
  linarith

theorem enoughBits (h : Height v) (mp : 0 < M) (mu : M ≤ exp (3*v))
    {n : ℕ} (nm : (n:ℝ) ≤ M^2) : n+1 < 2^bits v := by
  have v0 := pos h
  have l : 1/2 ≤ log (2:ℝ) := by
    linarith only [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  have r : log 2 + 6*v < (bits v:ℝ) * log 2 := by
    have t : 20*v ≤ (bits v:ℝ) := Nat.le_ceil _
    have k := mul_le_mul t l (by norm_num) (Nat.cast_nonneg _)
    linarith only [k,h.one,log_le_self (by norm_num : (0:ℝ) ≤ 2)]
  have p : 1 ≤ exp (6*v) := one_le_exp (by positivity)
  have d : exp (3*v)^2 = exp (6*v) := by
    rw [← exp_nat_mul]
    norm_num
    ring_nf
  have n1 : (n:ℝ) ≤ exp (6*v) :=
    nm.trans ((pow_le_pow_left₀ mp.le mu 2).trans_eq d)
  have t : 2*exp (6*v) < (2:ℝ)^bits v := by
    rw [← log_lt_log_iff (by positivity) (by positivity),
      log_mul (by norm_num) (by positivity),log_exp,log_pow]
    exact r
  exact_mod_cast (show (n:ℝ)+1 < (2:ℝ)^bits v by linarith only [t,p,n1])

theorem tinyLog (h : Height v) : 10^25 * v^(0.07:ℝ) ≤ v := by
  have p := pos h
  rw [← log_le_log_iff (by positivity) p,
    log_mul (by norm_num) (by positivity),log_rpow p,log_pow]
  push_cast
  linarith only [h.large,log_le_self (by norm_num : (0:ℝ) ≤ 10)]

theorem bitPrice (h : Height v) : (bits v:ℝ) ≤ exp (v^(0.07:ℝ)) := by
  have vp := pos h
  have l : (bits v:ℝ) ≤ 21*v := by
    linarith only [show (bits v:ℝ) < 20*v+1 from Nat.ceil_lt_add_one (by positivity),h.one]
  apply l.trans
  rw [← log_le_log_iff (by positivity) (exp_pos _),log_mul (by norm_num) vp.ne',log_exp]
  exact le_trans (by linarith only [h.large,logPower h,log_le_self (by norm_num : (0:ℝ) ≤ 21)])
    (rpow_le_rpow_of_exponent_le h.one (by norm_num : (0.038:ℝ) ≤ 0.07))

theorem allowanceBoth (h : Height v) :
    separation v ≤ allowance v ∧ smoothScale v ≤ allowance v := by
  let e := exp (v^(0.07:ℝ))
  let t := exp (v/10^14)
  have vp := pos h
  have ep : 0 < e := exp_pos _
  have tp : 0 < t := exp_pos _
  have a : 2053 ≤ e := by
    apply le_trans _ (add_one_le_exp _)
    apply le_trans _ (add_le_add
      (rpow_le_rpow_of_exponent_le h.one (by norm_num : (0.038:ℝ) ≤ 0.07)) le_rfl)
    linarith only [h.large,logPower h]
  have eu : 1 ≤ e := by linarith only [a]
  have tu : 1 ≤ t := one_le_exp (by positivity)
  have d : (discard v:ℝ) ≤ e := Nat.floor_le ep.le
  have b : (bits v:ℝ) ≤ e := bitPrice h
  have u : 1 ≤ e^2*t := one_le_mul_of_one_le_of_one_le (one_le_pow₀ eu) tu
  have y : e*t ≤ e^2*t :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ eu (by decide)) tp.le
  have z : 2053 * (e^2*t) ≤ allowance v := by
    apply (mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ e^2*t)).trans
    unfold e t allowance
    rw [← exp_nat_mul,← exp_add,← exp_add,exp_le_exp]
    push_cast
    linarith only [tinyLog h,vp]
  constructor
  · apply le_trans _ z
    unfold separation flat
    calc
      _ ≤ 5 + 2048*e*(e*t) := by unfold t; gcongr
      _ ≤ _ := by linarith only [u]
  apply le_trans _ z
  unfold smoothScale flat
  calc
    _ ≤ 40*(1+e*t) := by unfold t; gcongr
    _ ≤ _ := by linarith only [u,y]

#print axioms enoughBits
#print axioms allowanceBoth
#print axioms differenceScale
end Rates
end Gap287.G41.Double
