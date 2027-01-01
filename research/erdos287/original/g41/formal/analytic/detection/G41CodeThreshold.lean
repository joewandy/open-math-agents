import Erdos287.FactorableUpper.CodedDetection
import Erdos287.FactorableUpper.Separation

/-! Adapted from Erdos287/FactorableUpper/EncodingThreshold and
CodedDetection at the pinned Galuisss revision, Apache-2.0.
The earlier quarter-power threshold is larger than the endpoints
needed here. Replace it by 10^30 throughout and reprove the
logarithmic estimate, retaining the original code and modulus. -/
noncomputable section
namespace Gap287.G41.Codes
open Erdos287 Erdos287.FactorableUpper Finset
set_option maxHeartbeats 2600000

theorem codeScale_bounds {N : ℝ} (hN : (10 : ℝ)^30 ≤ N) :
    N ^ 3 ≤ (codeScale N : ℝ) ∧ (codeScale N : ℝ) ≤ 2 * N ^ 3 := by
  have hN1 : 1 ≤ N := (by norm_num : (1 : ℝ) ≤ 10 ^ 30).trans (hN)
  have hpow1 : 1 ≤ N ^ 3 := one_le_pow₀ hN1
  exact ⟨Nat.le_ceil _, by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ N ^ 3 by positivity)
    change (codeScale N : ℝ) < N ^ 3 + 1 at hc
    linarith⟩

theorem codeModulus_bounds {N : ℝ} (hN : (10 : ℝ)^30 ≤ N) :
    N ^ 6 ≤ (codeModulus N : ℝ) ∧ (codeModulus N : ℝ) ≤ 2 * N ^ 6 := by
  have hN1 : 1 ≤ N := (by norm_num : (1 : ℝ) ≤ 10 ^ 30).trans (hN)
  have hpow1 : 1 ≤ N ^ 6 := one_le_pow₀ hN1
  exact ⟨Nat.le_ceil _, by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ N ^ 6 by positivity)
    change (codeModulus N : ℝ) < N ^ 6 + 1 at hc
    linarith⟩

theorem codeModulus_ne_zero {N : ℝ} (hN : (10 : ℝ)^30 ≤ N) :
    codeModulus N ≠ 0 := by
  have hreal : (0 : ℝ) < codeModulus N :=
    (pow_pos ((show 0 < N from lt_of_lt_of_le (by positivity) hN)) 6).trans_le (codeModulus_bounds hN).1
  exact Nat.ne_of_gt (by exact_mod_cast hreal)

theorem codeModulus_log_budget {N : ℝ} (hN : (10 : ℝ)^30 ≤ N) :
    3 + 2 * Real.log (codeModulus N : ℝ) ≤ 15 * Real.log N := by
  have hN0 := (show 0 < N from lt_of_lt_of_le (by positivity) hN)
  have hq0 : (0 : ℝ) < codeModulus N := by
    exact_mod_cast Nat.pos_of_ne_zero (codeModulus_ne_zero hN)
  have hlog := Real.log_le_log hq0 (codeModulus_bounds hN).2
  rw [Real.log_mul (by norm_num) (pow_ne_zero 6 hN0.ne'), Real.log_pow] at hlog
  have hv : (2:ℝ) ≤ Real.log N := by
    have l := Real.log_le_log (by positivity : (0:ℝ) < 10^30) hN
    rw [Real.log_pow] at l
    have w := Real.log_le_log (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) ≤ 10)
    push_cast at l
    linarith only [l,w,Real.log_two_gt_d9]
  have h2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num at hlog
  linarith

theorem codeScale_separation {N : ℝ} (hN : (10 : ℝ)^30 ≤ N) :
    (10 : ℝ) ^ 18 + 3 < (codeScale N : ℝ) / (4 * N) := by
  have hN0 := (show 0 < N from lt_of_lt_of_le (by positivity) hN)
  have hbig := hN
  have hsq : (10 : ℝ) ^ 60 ≤ N ^ 2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10 ^ 30) hbig 2
    simpa only [← pow_mul] using h
  have hcoef : 4 * ((10 : ℝ) ^ 18 + 3) < N ^ 2 :=
    lt_of_lt_of_le (by norm_num : 4 * ((10 : ℝ) ^ 18 + 3) < 10 ^ 60) hsq
  have hm := mul_lt_mul_of_pos_right hcoef hN0
  have hmin := (codeScale_bounds hN).1
  apply (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * N)).mpr
  nlinarith only [hm, hmin]

theorem codeLinear_rosser_test {ι : Type*} [Fintype ι] (a p : ι → ℕ)
    (hp : ∀ i, 1 ≤ p i) {D N : ℝ} (hN : (10 : ℝ)^30 ≤ N)
    (hD : 1 < D) (hDN : D ≤ N) (ha : ∑ i, a i ≤ 10 ^ 18 + 2) :
    codeLinear (codeScale N) a p ≤
        ⌊(codeScale N : ℝ) * Real.log ((⌈D⌉₊ : ℝ) - 1 / 2)⌋₊ ↔
      ((∏ i, p i ^ a i : ℕ) : ℝ) < D := by
  apply Erdos287.FactorableUpper.codeLinear_rosser_test _ a p hp hD hDN
  have haR : ((∑ i, a i : ℕ) : ℝ) ≤ (10 : ℝ) ^ 18 + 2 := by exact_mod_cast ha
  exact lt_of_le_of_lt haR (by linarith [codeScale_separation hN])

theorem codeLinear_no_wrap {ι : Type*} [Fintype ι] (a p : ι → ℕ)
    (hp : ∀ i, 1 ≤ p i) {N : ℝ} (hN : (10 : ℝ)^30 ≤ N)
    (hpN : ∀ i, (p i : ℝ) ≤ N) (ha : ∑ i, a i ≤ 10 ^ 18 + 2) :
    4 * (codeLinear (codeScale N) a p + 1) ≤ codeModulus N := by
  have hN0 := (show 0 < N from lt_of_lt_of_le (by positivity) hN)
  have hNbig := hN
  have hN1 : 1 ≤ N := (by norm_num : (1 : ℝ) ≤ 10 ^ 30).trans hNbig
  have hlogN0 : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hlogN : Real.log N ≤ N := Real.log_le_self hN0.le
  have haR : ((∑ i, a i : ℕ) : ℝ) ≤ (10 : ℝ) ^ 18 + 2 := by exact_mod_cast ha
  have haN : ((∑ i, a i : ℕ) : ℝ) ≤ N := by
    have hnum : (10 : ℝ) ^ 18 + 2 ≤ 10 ^ 30 := by norm_num
    exact haR.trans (hnum.trans hNbig)
  have hlogLinear0 : 0 ≤ logLinear a p := by
    apply Finset.sum_nonneg
    intro i hi
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hp i))
  have hlogLinear : logLinear a p ≤ N ^ 2 := by
    calc
      _ ≤ ∑ i, (a i : ℝ) * Real.log N := Finset.sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_left (Real.log_le_log
          (by exact_mod_cast (show 0 < p i by have := hp i; omega)) (hpN i)) (Nat.cast_nonneg _))
      _ = ((∑ i, a i : ℕ) : ℝ) * Real.log N := by rw [Nat.cast_sum, Finset.sum_mul]
      _ ≤ N * N := mul_le_mul haN hlogN hlogN0 hN0.le
      _ = _ := by ring
  have hcode : (codeLinear (codeScale N) a p : ℝ) ≤ 2 * N ^ 5 := by
    have hm := mul_le_mul (codeScale_bounds hN).2 hlogLinear hlogLinear0 (by positivity : 0 ≤ 2 * N ^ 3)
    exact (codeLinear_bounds (codeScale N) a p hp).2.trans (hm.trans_eq (by ring))
  have hN12 : 12 ≤ N := (by norm_num : (12 : ℝ) ≤ 10 ^ 30).trans hNbig
  have hN5 : 1 ≤ N ^ 5 := one_le_pow₀ hN1
  have hmul := mul_le_mul_of_nonneg_right hN12 (pow_nonneg hN0.le 5)
  have hmod : N ^ 6 ≤ (codeModulus N : ℝ) := Nat.le_ceil _
  have hreal : (4 : ℝ) * ((codeLinear (codeScale N) a p : ℝ) + 1) ≤ codeModulus N := by
    nlinarith only [hcode, hN5, hmul, hmod]
  exact_mod_cast hreal

theorem codeThreshold_no_wrap {D N : ℝ} (hN : (10 : ℝ)^30 ≤ N)
    (hD : 1 < D) (hDN : D ≤ N) : 4 * (codeThreshold N D + 1) ≤ codeModulus N := by
  have hN0 := (show 0 < N from lt_of_lt_of_le (by positivity) hN)
  have hbig := hN
  have hN1 : 1 ≤ N := (by norm_num : (1 : ℝ) ≤ 10 ^ 30).trans hbig
  have hC2 : 2 ≤ ⌈D⌉₊ := Nat.add_one_le_ceil_iff.mpr (by simpa using hD)
  have hC2R : (2 : ℝ) ≤ ⌈D⌉₊ := by exact_mod_cast hC2
  have hh0 : 0 < (⌈D⌉₊ : ℝ) - 1 / 2 := by linarith
  have hhalf : (⌈D⌉₊ : ℝ) - 1 / 2 ≤ 2 * N := by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ D by linarith)
    linarith
  have hlog0 : 0 ≤ Real.log ((⌈D⌉₊ : ℝ) - 1 / 2) := Real.log_nonneg (by linarith)
  have hlog : Real.log ((⌈D⌉₊ : ℝ) - 1 / 2) ≤ 2 * N := by
    have hl := Real.log_le_log hh0 hhalf
    rw [Real.log_mul (by norm_num) hN0.ne'] at hl
    have h2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [Real.log_le_self hN0.le]
  have hfloor : (codeThreshold N D : ℝ) ≤
      (codeScale N : ℝ) * Real.log ((⌈D⌉₊ : ℝ) - 1 / 2) :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hlog0)
  have hm := mul_le_mul (codeScale_bounds hN).2 hlog hlog0 (by positivity : 0 ≤ 2 * N ^ 3)
  have hcode : (codeThreshold N D : ℝ) ≤ 4 * N ^ 4 := hfloor.trans (hm.trans_eq (by ring))
  have hsq : (20 : ℝ) ≤ N ^ 2 := by nlinarith [sq_nonneg (N - 1)]
  have hN4 : 1 ≤ N ^ 4 := one_le_pow₀ hN1
  have hmul := mul_le_mul_of_nonneg_right hsq (pow_nonneg hN0.le 4)
  have hmod := (codeModulus_bounds hN).1
  have hreal : (4 : ℝ) * ((codeThreshold N D : ℝ) + 1) ≤ codeModulus N := by
    nlinarith only [hcode, hN4, hmul, hmod]
  exact_mod_cast hreal

theorem logCode_lt_iff {N : ℝ} (hN : (10 : ℝ)^30 ≤ N)
    {p r : ℕ} (hp : 1 ≤ p) (hr : 1 ≤ r) (_hpN : (p : ℝ) ≤ N) (hrN : (r : ℝ) ≤ N) :
    logCode (codeScale N) p < logCode (codeScale N) r ↔ p < r := by
  constructor
  · intro h
    by_contra hpr
    exact (not_lt_of_ge (logCode_mono _ hr (by omega))) h
  · intro hpr
    have hN0 := (show 0 < N from lt_of_lt_of_le (by positivity) hN)
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
    have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    have hprR : (p : ℝ) + 1 ≤ r := by exact_mod_cast Nat.succ_le_of_lt hpr
    have hg := logarithmic_half_gap hp0 hr0 hN0 (by linarith) (by linarith : (r : ℝ) ≤ 2 * N)
    have hmul := mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (codeScale N))
    have hsep : 1 < (codeScale N : ℝ) * (1 / (4 * N)) := by
      simpa only [mul_one_div] using
        (show (1 : ℝ) < (codeScale N : ℝ) / (4 * N) by linarith [codeScale_separation hN])
    have hlo := (logCode_bounds (codeScale N) hr).1
    have hhi := (logCode_bounds (codeScale N) hp).2
    have hc : (logCode (codeScale N) p : ℝ) < logCode (codeScale N) r := by nlinarith
    exact_mod_cast hc

theorem product_interval_detection {ι : Type*} [Fintype ι] (a p : ι → ℕ)
    (hp : ∀ i, 1 ≤ p i) {D N : ℝ} (hN : (10 : ℝ)^30 ≤ N)
    [NeZero (codeModulus N)] (hpN : ∀ i, (p i : ℝ) ≤ N)
    (hD : 1 < D) (hDN : D ≤ N) (ha : ∑ i, a i ≤ 10 ^ 18 + 2) :
    intervalCount (codeModulus N) 0 (codeThreshold N D + 1)
        (codeLinear (codeScale N) a p : ZMod (codeModulus N)) =
      if ((∏ i, p i ^ a i : ℕ) : ℝ) < D then 1 else 0 := by
  have hH := codeThreshold_no_wrap hN hD hDN
  have hc := codeLinear_no_wrap a p hp hN hpN ha
  rw [intervalCount_nat_le (by omega : codeThreshold N D < codeModulus N)
    (by omega : codeLinear (codeScale N) a p < codeModulus N)]
  congr 1
  exact propext (codeLinear_rosser_test a p hp hN hD hDN ha)

theorem order_interval_detection {N : ℝ} (hN : (10 : ℝ)^30 ≤ N)
    [NeZero (codeModulus N)] {p r : ℕ} (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hpN : (p : ℝ) ≤ N) (hrN : (r : ℝ) ≤ N) :
    intervalCount (codeModulus N) 1 (codeModulus N / 2)
        ((logCode (codeScale N) r : ZMod (codeModulus N)) -
          (logCode (codeScale N) p : ZMod (codeModulus N))) =
      if p < r then 1 else 0 := by
  have hmargin := codeLinear_no_wrap (fun _ : Bool => 1) (fun b => if b then p else r)
    (by intro b; cases b <;> simp [hp, hr]) hN
    (by intro b; cases b <;> simp [hpN, hrN]) (by simp)
  simp only [codeLinear, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, one_mul] at hmargin
  rw [intervalCount_difference (by omega)]
  congr 1
  exact propext (logCode_lt_iff hN hp hr hpN hrN)

#print axioms order_interval_detection
#print axioms product_interval_detection
#print axioms codeModulus_log_budget
end Gap287.G41.Codes
