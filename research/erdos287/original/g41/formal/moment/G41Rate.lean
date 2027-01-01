import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The rate at the actual group size, retaining the reserved prime's
change to the wheel and the error on each harmonic sum. -/
noncomputable section
namespace Gap287.G41.Rate
open Real
set_option maxHeartbeats 2000000

theorem logs {k : ℕ} (size : k = 11*2^4079) :
    2828 < log (k:ℝ) ∧ log (k:ℝ) < 2831 ∧ (10:ℝ)^60 ≤ k := by
  have lo : 2^4082 ≤ k := by rw [size];decide +kernel
  have hi : k ≤ 2^4083 := by rw [size];decide +kernel
  have kp : 0 < k := (pow_pos (by decide : (0:ℕ) < 2) 4082).trans_le lo
  have h₁ := log_le_log (by positivity) (show (2:ℝ)^4082 ≤ k by exact_mod_cast lo)
  have h₂ := log_le_log (Nat.cast_pos.mpr kp) (show (k:ℝ) ≤ 2^4083 by exact_mod_cast hi)
  rw [log_pow] at h₁ h₂
  push_cast at h₁ h₂
  have good : 10^60 ≤ k := by rw [size];decide +kernel
  exact ⟨by linarith only [h₁,log_two_gt_d9],by linarith only [h₂,log_two_lt_d9],by exact_mod_cast good⟩

def height (k V : ℝ) := 0.01249 * V / (k * (log k - 19))
def cut (V : ℝ) := V / 10^14

theorem logQuotient {k V : ℝ} (kp : 10^60 ≤ k)
    (el : 2828 < log k) (eh : log k < 2831) (vp : 0 < V) :
    log k - 20 < log (1+cut V/height k V) ∧
    log (1+cut V/height k V) < log k - 19 := by
  have k0 : 0 < k := by linarith
  have hp : 0 < log k - 19 := by linarith
  have e1 : (2.718:ℝ)^20 < exp 20 := by
    rw [show (20:ℝ) = ((20 : ℕ) : ℝ)*1 by norm_num,exp_nat_mul]
    gcongr; linarith only [exp_one_gt_d9]
  have e2 : exp 19 < (2.719:ℝ)^19 := by
    rw [show (19:ℝ) = ((19 : ℕ) : ℝ)*1 by norm_num,exp_nat_mul]
    gcongr; linarith only [exp_one_lt_d9]
  have u : 1+cut V/height k V = 1+k*(log k-19)/(10^14*0.01249) := by
    unfold cut height
    field_simp
  rw [u]
  have lp : 0 < 1+k*(log k-19)/(10^14*0.01249) := by positivity
  constructor
  · rw [lt_log_iff_exp_lt lp,exp_sub,exp_log k0,div_lt_iff₀ (exp_pos _)]
    apply lt_trans _ (mul_lt_mul_of_pos_left e1 lp)
    linarith only [mul_lt_mul_of_pos_left el k0,k0]
  · rw [log_lt_iff_lt_exp lp,exp_sub,exp_log k0,lt_div_iff₀ (exp_pos _)]
    apply lt_trans (mul_lt_mul_of_pos_left e2 lp)
    linarith only [mul_lt_mul_of_pos_left eh k0,kp]

structure Harmonic (k V w w' I J : ℝ) : Prop where
  vp : 0 < V
  wp : 0 < w
  wp' : 0 < w'
  wheel : (1 - 1/(2*k))*w ≤ w'
  subset : w' ≤ w
  small : height k V ≤ cut V / 10^20
  error : k^4 ≤ (w'*height k V)/10^20
  ordinary : |I - w'*height k V * (cut V/(cut V+height k V))| ≤ k^4
  marked : |J - w'*height k V * log (1+cut V/height k V)| ≤ k^4

variable {k V w w' I J : ℝ}

theorem ratios (a : Harmonic k V w w' I J)
    (kp : 10^60 ≤ k) (el : 2828 < log k) (eh : log k < 2831) :
    0.9999999999 ≤ I/(w'*height k V) ∧ I/(w'*height k V) ≤ 1.0000000001 ∧
    log k - 20.001 ≤ J/(w'*height k V) ∧ J/(w'*height k V) ≤ log k - 18.999 ∧
    0.9999999999 ≤ w'/w ∧ w'/w ≤ 1 := by
  have vp := a.vp
  have k0 : 0 < k := by linarith
  have lk : 0 < log k - 19 := by linarith
  have h0 : 0 < height k V := by unfold height;positivity
  have hb : 0 < w'*height k V := mul_pos a.wp' h0
  have yc : 0 < cut V := by unfold cut;positivity
  have gh : 0.999999999999 ≤ cut V/(cut V+height k V) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [a.small,yc]
  have gl : cut V/(cut V+height k V) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨lh,uh⟩ := logQuotient kp el eh vp
  obtain ⟨i1,i2⟩ := abs_le.mp a.ordinary
  obtain ⟨j1,j2⟩ := abs_le.mp a.marked
  have e := a.error
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [le_div_iff₀ hb]
    linarith only [i1,e,hb,mul_le_mul_of_nonneg_left gh hb.le]
  · rw [div_le_iff₀ hb]
    linarith only [i2,e,hb,mul_le_mul_of_nonneg_left gl hb.le]
  · rw [le_div_iff₀ hb]
    linarith only [j1,e,hb,mul_lt_mul_of_pos_left lh hb]
  · rw [div_le_iff₀ hb]
    linarith only [j2,e,hb,mul_lt_mul_of_pos_left uh hb]
  · rw [le_div_iff₀ a.wp]
    apply le_trans _ a.wheel
    apply mul_le_mul_of_nonneg_right _ a.wp.le
    have h : (1:ℝ)/(2*k) ≤ 0.0000000001 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [kp]
    linarith
  · exact (div_le_one a.wp).mpr a.subset

def intensity (V w I J : ℝ) := J^2/(w*V*I)

theorem exactRate (a : Harmonic k V w w' I J) (kp : 10^60 ≤ k) (el : 2828 < log k) :
    k*intensity V w I J =
      0.01249*(w'/w)*(J/(w'*height k V))^2 / ((log k-19)*(I/(w'*height k V))) := by
  have k0 : 0 < k := by linarith
  have l : 0 < log k-19 := by linarith
  have v := a.vp
  have w0 := a.wp
  have wp := a.wp'
  unfold intensity height
  field_simp

theorem numeric {l i j r : ℝ}
    (lo : 2828 < l) (hi : l < 2831)
    (ii : 0.9999999999 ≤ i) (ij : i ≤ 1.0000000001)
    (jl : l - 20.001 ≤ j) (jh : j ≤ l - 18.999)
    (ro : 0.9999999999 ≤ r) (rh : r ≤ 1) :
    35 < 0.01249*r*j^2/((l-19)*i) ∧ 0.01249*r*j^2/((l-19)*i) < 36 ∧
    0.01249*j/((l-19)*i) < 0.0124901 ∧
    1.01*0.01249/(10^14*(l-19)*0.000009^2) < 1/10^9 := by
  have ip : 0 < i := by linarith
  have xp : 0 < l-19 := by linarith
  have al : 2828-20.001 ≤ j := by linarith
  have ah : j ≤ 2831-18.999 := by linarith
  have jl0 : (0:ℝ) ≤ 2828-20.001 := by norm_num
  have il : (2828-19)*0.9999999999 ≤ (l-19)*i := by gcongr
  have ih : (l-19)*i ≤ (2831-19)*1.0000000001 := by gcongr
  have vl : 0.01249*0.9999999999*(2828-20.001)^2 ≤ 0.01249*r*j^2 := by
    gcongr
  have vh : 0.01249*r*j^2 ≤ 0.01249*1*(2831-18.999)^2 := by gcongr
  refine ⟨?_,?_,?_,?_⟩
  · rw [lt_div_iff₀ (by positivity)]
    linarith only [vl,ih]
  · rw [div_lt_iff₀ (by positivity)]
    linarith only [vh,il]
  · rw [div_lt_iff₀ (by positivity)]
    linarith only [jh,lo,mul_le_mul_of_nonneg_left ii xp.le]
  · rw [div_lt_iff₀ (by positivity)]
    linarith only [lo]

theorem fromHarmonics {n : ℕ} (size : n = 11*2^4079)
    (a : Harmonic (n:ℝ) V w w' I J) :
    35 < n*intensity V w I J ∧ n*intensity V w I J < 36 := by
  obtain ⟨lo,hi,kp⟩ := logs size
  obtain ⟨ii,ij,jl,jh,ro,rh⟩ := ratios a kp lo hi
  have h := numeric lo hi ii ij jl jh ro rh
  rw [exactRate a kp lo]
  exact ⟨h.1,h.2.1⟩

#print axioms logs
#print axioms logQuotient
#print axioms ratios
#print axioms exactRate
#print axioms numeric
#print axioms fromHarmonics
end Gap287.G41.Rate
