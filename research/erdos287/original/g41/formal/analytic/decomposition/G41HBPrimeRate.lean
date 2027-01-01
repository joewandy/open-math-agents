import G41HBPrimeCore

/-! Uniform prime character cancellation on any interval above x^.05.
The lower endpoint is open and the upper endpoint is closed. -/
noncomputable section
namespace Gap287.G41.HB.PrimeCore
open Finset Real
open scoped Classical
set_option maxHeartbeats 1900000

variable {m n q d : ℕ} {x : ℝ}

private lemma root_bound {v : ℝ} (hv : (10:ℝ)^24 ≤ v) :
    (10:ℝ)^12 ≤ √v ∧ (10:ℝ)^12 * √v ≤ v := by
  have hp := (by norm_num : (0:ℝ) ≤ 10^24).trans hv
  have r : (10:ℝ)^12 ≤ √v := by
    rw [le_sqrt (by norm_num) hp,← pow_mul]
    exact hv
  refine ⟨r,(mul_le_mul_of_nonneg_right r (sqrt_nonneg v)).trans_eq (mul_self_sqrt hp)⟩

lemma modulus (hlog : (10:ℝ)^24 ≤ log x) (hm : 0.05*log x ≤ log m)
    (hq : (q:ℝ) ≤ exp (2*(log x)^(0.1:ℝ))) :
    exp 128 ≤ (m:ℝ) ∧ (q:ℝ) ≤ m := by
  have ml : 0 < log m := by linarith only [hlog,hm]
  have mp : 0 < (m:ℝ) := zero_lt_one.trans ((log_pos_iff (Nat.cast_nonneg _)).mp ml)
  have r := rpow_le_rpow_of_exponent_le (by linarith only [hlog] : 1 ≤ log x)
    (by norm_num : (0.1:ℝ) ≤ 1/2)
  rw [← sqrt_eq_rpow] at r
  constructor
  · rw [← le_log_iff_exp_le mp]
    linarith only [hlog,hm]
  apply hq.trans
  rw [← le_log_iff_exp_le mp]
  linarith only [r,(root_bound hlog).1,(root_bound hlog).2,hm]

theorem price (hlog : (10:ℝ)^24 ≤ log x) (lo : 0.05*log x ≤ log n)
    (hi : log n ≤ log x) :
    2*envelope n + 1 ≤ (n:ℝ) * exp (-((log x)^(0.15:ℝ))) := by
  have lv : 0 < log x := by linarith only [hlog]
  have ln : 0 < log n := by linarith only [lo,lv]
  have n1 : 1 ≤ (n:ℝ) := ((log_pos_iff (Nat.cast_nonneg _)).mp ln).le
  have np := zero_lt_one.trans_le n1
  have ltp : 0 < 1+log n := by positivity
  have lc : log (1+log n) ≤ 4*√(log x) := by
    have a := log_le_log ltp (show 1+log n ≤ (log x)^2 by
      nlinarith only [hi,hlog,mul_le_mul_of_nonneg_right hlog lv.le])
    rw [log_pow,Nat.cast_ofNat] at a
    have b := log_le_sub_one_of_pos (sqrt_pos.mpr lv)
    rw [log_sqrt lv.le] at b
    linarith only [a,b]
  have r := rpow_le_rpow_of_exponent_le (by linarith only [hlog] : 1 ≤ log x)
    (by norm_num : (0.15:ℝ) ≤ 1/2)
  rw [← sqrt_eq_rpow] at r
  have h1 : 1 ≤ (n:ℝ)^(31/32:ℝ) * (1+log n)^2 :=
    one_le_mul_of_one_le_of_one_le (one_le_rpow n1 (by norm_num))
      (one_le_pow₀ (by linarith only [ln]))
  calc
    _ ≤ (10:ℝ)^14 * (n:ℝ)^(31/32:ℝ) * (1+log n)^2 := by
      unfold envelope
      linarith only [h1]
    _ ≤ _ := by
      rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
        log_mul (by positivity) (by positivity),log_mul np.ne' (exp_pos _).ne',
        log_exp,log_pow,log_pow,log_rpow np]
      norm_num only [Nat.cast_ofNat]
      linarith only [lo,lc,r,(root_bound hlog).1,(root_bound hlog).2,
        log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]

/-- Uniform also in the coprimality mask and in empty intervals. -/
theorem signed [NeZero q] (hlog : (10:ℝ)^24 ≤ log x)
    (lo : 0.05 * log x ≤ log m) (hi : log n ≤ log x)
    (hq : (q:ℝ) ≤ exp (2*(log x)^(0.1:ℝ))) (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hd : 1 ≤ d) :
    ‖∑ i ∈ (Ioc m n).filter Nat.Prime, (if i.Coprime d then (1:ℂ) else 0)*χ i‖ ≤
      (n:ℝ) * (d.divisors.card:ℝ)^2 * exp (-((log x)^(0.15:ℝ))) := by
  by_cases lt : m < n
  · obtain ⟨e,u⟩ := modulus hlog lo hq
    have np := (exp_pos _).trans_le e
    have low := lo.trans (log_le_log np (Nat.cast_le.mpr lt.le))
    have τ : (1:ℝ) ≤ d.divisors.card := by
      exact_mod_cast (one_le_card.mpr ⟨1,Nat.one_mem_divisors.mpr (Nat.ne_of_gt hd)⟩)
    have τ2 : (d.divisors.card:ℝ) ≤ (d.divisors.card:ℝ)^2 :=
      le_self_pow₀ τ (by decide : 2 ≠ (0:ℕ))
    have pos : 0 ≤ 2 * envelope n := by
      unfold envelope
      positivity
    apply (mask χ m n hd).trans
    calc
      _ ≤ 2*envelope n * (d.divisors.card:ℝ)^2 + (d.divisors.card:ℝ)^2 :=
        add_le_add ((interval χ hχ e u lt).trans (le_mul_of_one_le_right pos (τ.trans τ2))) τ2
      _ = (2*envelope n + 1) * (d.divisors.card:ℝ)^2 := by rw [add_mul,one_mul]
      _ ≤ _ := by
        rw [mul_right_comm (n:ℝ)]
        exact mul_le_mul_of_nonneg_right (price hlog low hi) (by positivity)
  rw [Ioc_eq_empty_of_le (le_of_not_gt lt),filter_empty,sum_empty,norm_zero]
  positivity

#print axioms modulus
#print axioms price
#print axioms signed
end Gap287.G41.HB.PrimeCore
end
