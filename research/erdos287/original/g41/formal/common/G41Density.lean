import G41Pool
import G41Size

/-! The power and count comparisons at the stated G41 threshold. -/
namespace Gap287.G41.Common
open Finset Real
set_option maxHeartbeats 2500000

noncomputable def lengthScale (B : Forms) (M : ℕ) : ℝ := (B.S:ℝ) * M / B.D

noncomputable def classSize (B : Forms) (M : ℕ) : ℝ := 0.002 * lengthScale B M / B.W

variable {M : ℕ} {R : Finset ℕ} {P Q : ℕ → ℝ} {N I t : ℝ}
variable (B : Forms) (big : Family.threshold (Family.exponent 4083 4079) ≤ M)
include big

theorem logSaving :
    250000 * B.k * log (log (M:ℝ)) < log (M:ℝ) := by
  have kp : (2:ℝ) ≤ B.k := by exact_mod_cast B.kLower
  have lp : 0 < log (M:ℝ) := by linarith only [B.logLarge big]
  have wide : 500000 * B.k < log (log (M:ℝ)) := by nlinarith only [B.scale big,kp]
  have ll : 0 < log (log (M:ℝ)) := by linarith
  have room := pow_div_factorial_le_exp _ ll.le 2
  rw [exp_log lp] at room
  norm_num [Nat.factorial] at room
  linarith only [mul_lt_mul_of_pos_right wide ll,room]

theorem advertisedPower :
    (M:ℝ)^(0.999:ℝ) < (M:ℝ) / (log M)^(250*B.k) := by
  have mp : (0:ℝ) < M := by exact_mod_cast (show 0 < M by have := Forms.large big; omega)
  have lp : 0 < log (M:ℝ) := by linarith only [B.logLarge big]
  rw [← log_lt_log_iff (by positivity) (by positivity),log_rpow mp,
    log_div mp.ne' (by positivity),log_pow]
  push_cast
  linarith only [logSaving B big]

theorem thinningRoom :
    3 * ((M:ℝ) / (log M)^(250*B.k)) <
      (M:ℝ) / ((B.k:ℝ)^6 * (log M)^(243*B.k)) := by
  have kp : (2:ℝ) ≤ B.k := by exact_mod_cast B.kLower
  have mp : (0:ℝ) < M := by exact_mod_cast (show 0 < M by have := Forms.large big; omega)
  have lp : 0 < log (M:ℝ) := by linarith only [B.logLarge big]
  have large : 3 * (B.k:ℝ)^6 < (log M)^(7*B.k) := by
    rw [← log_lt_log_iff (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
      log_pow,log_pow]
    push_cast
    have ll : 100000 < log (log (M:ℝ)) := by nlinarith only [B.scale big,kp]
    linarith only [B.kLog,log_le_self (by norm_num : (0:ℝ) ≤ 3),
      mul_lt_mul_of_pos_left ll (show (0:ℝ) < B.k by linarith),kp]
  rw [show 250*B.k = 243*B.k + 7*B.k by omega,pow_add]
  field_simp
  linarith only [large]

theorem denominatorSaving :
    500*(B.D:ℝ)*(B.k:ℝ)^(12*B.k) < (log M)^B.k := by
  have kp : (2:ℝ) ≤ B.k := by exact_mod_cast B.kLower
  have lp : 0 < log (M:ℝ) := by linarith only [B.logLarge big]
  have dp : (0:ℝ) < B.D := by exact_mod_cast (show 0 < B.D by have := B.dp; omega)
  have d := log_lt_log dp
    (show (B.D:ℝ) < (B.k:ℝ)^(1000*B.k^3 : ℕ) by exact_mod_cast B.db)
  rw [log_pow] at d
  push_cast at d
  rw [← log_lt_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by norm_num) dp.ne',log_pow,log_pow]
  push_cast
  have kpos : (0:ℝ) < B.k := by linarith
  have k3 : (B.k:ℝ) ≤ (B.k:ℝ)^3 := by
    simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ B.k by linarith) (show 1 ≤ 3 by decide)
  linarith only [d, k3, kp, log_le_self (by norm_num : (0:ℝ) ≤ 500),
    mul_lt_mul_of_pos_left (B.scale big) kpos,
    mul_lt_mul_of_pos_left B.kLog kpos,
    mul_lt_mul_of_pos_left B.kLog (pow_pos kpos 3)]

theorem scaleRange : 1 < lengthScale B M ∧ lengthScale B M ≤ M := by
  have kp : (2:ℝ) ≤ B.k := by exact_mod_cast B.kLower
  have lp : 0 < log (M:ℝ) := by linarith only [B.logLarge big]
  have mp : (0:ℝ) < M := by exact_mod_cast (show 0 < M by have := Forms.large big; omega)
  have dp : (0:ℝ) < B.D := by exact_mod_cast (show 0 < B.D by have := B.dp; omega)
  have sp : (1:ℝ) ≤ B.S := by exact_mod_cast (show 1 ≤ B.S from B.sp)
  have sd : (B.S:ℝ) ≤ B.D := by exact_mod_cast (show B.S ≤ B.D by have := B.dp; omega)
  have cap : (log M)^B.k < (M:ℝ) := by
    rw [← log_lt_log_iff (by positivity) mp,log_pow]
    linarith only [logSaving B big, lp]
  have dlt : (B.D:ℝ) < M := by
    linarith only [dp,(denominatorSaving B big).trans cap,
      mul_le_mul_of_nonneg_left (one_le_pow₀ (show (1:ℝ) ≤ B.k by linarith) (n:=12*B.k)) dp.le]
  unfold lengthScale
  rw [lt_div_iff₀ dp,one_mul,div_le_iff₀ dp,mul_comm (M:ℝ)]
  exact ⟨dlt.trans_le (le_mul_of_one_le_left mp.le sp),mul_le_mul_of_nonneg_right sd mp.le⟩

theorem classPositive (wp : 0 < B.W) : 0 < classSize B M := by
  have xp := (scaleRange B big).1
  unfold classSize
  exact div_pos (mul_pos (by norm_num) (zero_lt_one.trans xp)) (by exact_mod_cast wp)

theorem density (wp : 0 < B.W)
    (classes : 1 / (B.k:ℝ)^(12*B.k) ≤ (R.card:ℝ) / B.W) :
    (M:ℝ) / (log M)^B.k < R.card * classSize B M := by
  have kp : (2:ℝ) ≤ B.k := by exact_mod_cast B.kLower
  have lp : 0 < log (M:ℝ) := by linarith only [B.logLarge big]
  have mp : (0:ℝ) < M := by exact_mod_cast (show 0 < M by have := Forms.large big; omega)
  have dp : (0:ℝ) < B.D := by exact_mod_cast (show 0 < B.D by have := B.dp; omega)
  have sp : (1:ℝ) ≤ B.S := by exact_mod_cast (show 1 ≤ B.S from B.sp)
  have xp : (M:ℝ)/B.D ≤ lengthScale B M :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_left mp.le sp) dp.le
  calc
    _ < 1 / (B.k:ℝ)^(12*B.k) * (0.002 * ((M:ℝ)/B.D)) := by
      field_simp
      linarith only [denominatorSaving B big]
    _ ≤ (R.card:ℝ)/B.W * (0.002 * lengthScale B M) :=
      mul_le_mul classes (mul_le_mul_of_nonneg_left xp (by norm_num)) (by positivity) (by positivity)
    _ = _ := by unfold classSize; ring

theorem fourthRoom :
    2*(1+log (lengthScale B M))^(240*B.k) ≤ (log M)^(242*B.k) := by
  have kp : (2:ℝ) ≤ B.k := by exact_mod_cast B.kLower
  have lp : 1 < log (M:ℝ) := by linarith only [B.logLarge big]
  have ll : 100000 < log (log (M:ℝ)) := by nlinarith only [B.scale big,kp]
  obtain ⟨xp,xm⟩ := scaleRange B big
  have ratio := log_le_log (zero_lt_one.trans xp) xm
  have coeff : (2:ℝ)*2^(240*B.k) ≤ (log M)^(2*B.k) := by
    have l : 0 < log (M:ℝ) := zero_lt_one.trans lp
    apply le_of_lt
    rw [← log_lt_log_iff (by positivity) (by positivity),
      log_mul (by norm_num) (by positivity),log_pow,log_pow]
    push_cast
    have k0 : (0:ℝ) < B.k := by linarith
    linarith only [mul_lt_mul_of_pos_left ll k0, kp, log_two_lt_d9,
      mul_lt_mul_of_pos_left log_two_lt_d9 k0]
  have base : 0 ≤ 1 + log (lengthScale B M) := by linarith only [log_pos xp]
  have up : 1 + log (lengthScale B M) ≤ 2*log M := by linarith
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ base up _) (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [mul_pow,← mul_assoc,show 242*B.k = 2*B.k + 240*B.k by omega,pow_add]
  exact mul_le_mul_of_nonneg_right coeff (pow_nonneg (zero_lt_one.trans lp).le _)

/-- Normalize after pooling. N is the continuous mass of all classes, not
the integer number of sampled arguments. -/
theorem concentration (dense : (M:ℝ) / (log M)^B.k < N) (ip : 1 ≤ I)
    (four : ∑ n ∈ pooled B M R, P n^4 ≤ 2*N*(1+log (lengthScale B M))^(240*B.k)) :
    ∑ n ∈ pooled B M R, (1 / (N * I^B.k) * P n^2)^2 ≤ (log M)^(243*B.k) / M := by
  have mp : (0:ℝ) < M := by exact_mod_cast (show 0 < M by have := Forms.large big; omega)
  have lp : 0 < log (M:ℝ) := by linarith only [B.logLarge big]
  have np : 0 < N := lt_trans (by positivity) dense
  have coeff : 1 / (N * I^B.k) ≤ 1 / N :=
    one_div_le_one_div_of_le np (le_mul_of_one_le_right np.le (one_le_pow₀ ip))
  have eq : ∑ n ∈ pooled B M R, (1 / (N * I^B.k) * P n^2)^2 =
      (1 / (N * I^B.k))^2 * ∑ n ∈ pooled B M R, P n^4 := by
    simp only [mul_pow,← pow_mul,← mul_sum]
  have fourth : ∑ n ∈ pooled B M R, P n^4 ≤ N * (log M)^(242*B.k) := by
    apply four.trans
    rw [mul_comm 2 N,mul_assoc]
    exact mul_le_mul_of_nonneg_left (fourthRoom B big) np.le
  rw [eq]
  apply (mul_le_mul (pow_le_pow_left₀ (by positivity) coeff 2) fourth
    (sum_nonneg fun _ _ => by positivity) (by positivity)).trans
  rw [show 243*B.k = 242*B.k + B.k by omega,pow_add]
  have h := (div_lt_iff₀ (pow_pos lp B.k)).mp dense
  field_simp
  linarith only [h]

theorem frequent (wp : 0 < B.W)
    (classes : 1 / (B.k:ℝ)^(12*B.k) ≤ (R.card:ℝ) / B.W)
    (ip : 1 ≤ I) (ht : 35 ≤ t)
    (mom : ∀ r ∈ R, Six B M r P Q (1 / (classSize B M * I^B.k)) t)
    (four : ∀ r ∈ R, ∑ n ∈ sampleAt B M r, P n^4 ≤
      2 * classSize B M * (1+log (lengthScale B M))^(240*B.k)) :
    ∃ i ∈ range B.k, ∃ j ∈ range B.k, ∃ E : Finset ℕ,
      3*((M:ℝ) / (log M)^(250*B.k)) < E.card ∧
      ∀ n ∈ E, n ∈ pooled B M R ∧ eligible B n i j := by
  have mp : 0 < M := by have := Forms.large big; omega
  have kp : 0 < B.k := by have := B.kLower; omega
  have lp : 0 < log (M:ℝ) := by linarith only [B.logLarge big]
  have dense := density B big wp classes
  have nonempty : R.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero,zero_mul] at dense
    exact (not_lt.mpr (by positivity)) dense
  have hs := pooledSurplus nonempty (classPositive B big wp) ip ht mom
  have bound := concentration B big dense ip (pooledFourth four)
  obtain ⟨i,hi,j,hj,E,size,hits⟩ := manyLabels
    (v:=fun n => 1 / (R.card * classSize B M * I^B.k) * P n^2)
    kp mp lp (fun _ _ => by have := classPositive B big wp; positivity) hs bound
  exact ⟨i,hi,j,hj,E,(thinningRoom B big).trans size,hits⟩

#print axioms logSaving
#print axioms advertisedPower
#print axioms thinningRoom
#print axioms denominatorSaving
#print axioms scaleRange
#print axioms classPositive
#print axioms density
#print axioms fourthRoom
#print axioms concentration
#print axioms frequent
end Gap287.G41.Common
