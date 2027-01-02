import G41Size
import G41Rate
import G41Divisors

/-! Working lengths at the original maximum, without evaluating the tower. -/
noncomputable section
namespace Gap287.G41.Length
open Real Finset
set_option maxHeartbeats 2200000

def X (b : Forms) (M : ℕ) : ℝ := (b.S:ℝ)*M/b.D
def V (b : Forms) (M : ℕ) := log (X b M)
def mass (b : Forms) (M : ℕ) : ℝ := 0.002 * X b M / b.W

theorem grow {k l : ℝ} (hk : 10^60 ≤ k) (hl : 1 < l)
    (scale : 6000*4083*k^2 < log l) :
    10^14*k^4 < l := by
  have pk : 0 < k := by linarith
  rw [← log_lt_log_iff (by positivity) (by linarith : 0 < l),
      log_mul (by norm_num) (by positivity), log_pow,log_pow]
  push_cast
  nlinarith only [log_le_self pk.le,log_le_self (by norm_num : (0:ℝ) ≤ 10),scale,hk]

variable (b : Forms) {M : ℕ}
theorem denominator : 0 < b.D := by have := b.dp;omega
theorem endpoint (m : 0 < M) : 0 < X b M := by
  have h := b.sp
  have g := denominator b
  unfold X
  positivity

theorem multiplier {i : ℕ} (hi : i ∈ range b.k) : b.c i ∣ b.D := by
  have m : b.c i ∣ b.D + (b.u + b.h i) := by
    simpa only [mul_one] using (show b.c i ∣ b.D*1 + (b.u+b.h i) from ⟨b.T i 1,(b.eqn i hi 1).symm⟩)
  have n : b.c i ∣ b.u + b.h i := by
    simpa using (show b.c i ∣ b.D*0 + (b.u+b.h i) from ⟨b.T i 0,(b.eqn i hi 0).symm⟩)
  exact (Nat.dvd_add_iff_left n).mpr m

theorem bigD : log (10*(b.D:ℝ)) ≤ 10^7 * (b.k:ℝ)^3 := by
  have lp : (0:ℝ) < b.D := by exact_mod_cast denominator b
  have h := log_lt_log lp (show (b.D:ℝ) < (b.k:ℝ) ^ (1000*b.k^3:ℕ) by exact_mod_cast b.db)
  rw [log_pow] at h
  push_cast at h
  rw [log_mul (by norm_num) lp.ne']
  have x := (Rate.logs b.size).2.2
  have kk : (1:ℝ) ≤ b.k := by linarith
  linarith only [h,log_le_self (by norm_num : (0:ℝ) ≤ 10),
    mul_le_mul_of_nonneg_right b.kLog.le (show (0:ℝ) ≤ b.k^3 by positivity),
    one_le_pow₀ (n := 3) kk]

variable (big : Family.threshold (Family.exponent 4083 4079) ≤ M)
include big

theorem half : log (M:ℝ)/2 < V b M := by
  have sp : (0:ℝ) < b.S := by exact_mod_cast b.sp
  have dp : (0:ℝ) < b.D := by exact_mod_cast denominator b
  have mp : (0:ℝ) < M := by exact_mod_cast (show 0 < M by have := Forms.large big;omega)
  have h : log (b.D:ℝ) ≤ log (10*b.D:ℝ) := log_le_log dp (by linarith)
  have k := (Rate.logs b.size).2.2
  have a := grow k (by linarith [b.logLarge big]) (b.scaleStrong big)
  have s := log_nonneg (show (1:ℝ) ≤ b.S by exact_mod_cast b.sp)
  have k1 : (1:ℝ) ≤ b.k := by linarith
  have k4 : (b.k:ℝ)^3 ≤ (b.k:ℝ)^4 := pow_le_pow_right₀ k1 (by decide)
  rw [V,X,log_div (by positivity) dp.ne',log_mul sp.ne' mp.ne']
  linarith only [a,s,h,k4,bigD b,one_le_pow₀ (n := 3) k1]

theorem logPower : 0 < V b M := by linarith [half b big,b.logLarge big]

theorem tower : (2:ℝ)^(2^(3*b.k^2):ℕ) ≤ X b M := by
  have l := b.logLarge big
  have m : 0 < log (M:ℝ) := by linarith
  have v := logPower b big
  have xp := endpoint b (show 0 < M by have := Forms.large big;omega)
  rw [← log_le_log_iff (by positivity) xp,log_pow]
  change _ ≤ V b M
  have f : (2:ℝ)^(3*b.k^2:ℕ) ≤ V b M := by
    rw [← log_le_log_iff (by positivity) v,log_pow]
    have h := log_lt_log (by positivity) (half b big)
    rw [log_div m.ne' (by norm_num)] at h
    push_cast
    have k : (2:ℝ) ≤ b.k := by exact_mod_cast b.kLower
    have g := mul_le_mul_of_nonneg_right log_two_lt_d9.le (sq_nonneg (b.k:ℝ))
    nlinarith only [h,k,g,b.scaleStrong big,log_two_lt_d9]
  push_cast
  exact le_trans (mul_le_of_le_one_right (by positivity) (by linarith [log_two_lt_d9] : log 2 ≤ 1)) f

theorem divisorCost {n : ℕ} {L : ℝ} (hl : 1 ≤ L)
    (hs : (n:ℝ) ≤ X b M ^ (10*b.k) * L^2) :
    (n.divisors.card:ℝ) ≤ X b M ^ (1/10^55 : ℝ) * L^(1/32 : ℝ) :=
  Divisors.fourier (by exact_mod_cast (Rate.logs b.size).2.2) (tower b big) hl hs

theorem relative :
    log (10*(b.D:ℝ))/V b M ≤ 0.000001/(b.k:ℝ) := by
  have k := (Rate.logs b.size).2.2
  have a := grow k (by linarith [b.logLarge big]) (b.scaleStrong big)
  have p : 0 < (b.k:ℝ) := by linarith
  rw [div_le_div_iff₀ (logPower b big) p]
  linarith only [mul_le_mul_of_nonneg_right (bigD b) p.le,a,half b big,
    show (0:ℝ) ≤ (b.k:ℝ)^4 by positivity]

theorem forms {n i : ℕ} (hi : i ∈ range b.k) (hn : n ∈ b.sample M) :
    V b M ≤ log (b.T i n : ℝ) ∧
    log (b.T i n : ℝ) / V b M ≤ 1+0.000001/(b.k:ℝ) := by
  have dl := denominator b
  have dr : (0:ℝ) < b.D := by exact_mod_cast dl
  obtain ⟨lo,up⟩ := b.interval hn
  have small := b.offset big hi
  have eq := b.eqn i hi n
  have p := b.cp i hi
  have ca : b.c i ≤ b.D := Nat.le_of_dvd dl (multiplier b hi)
  have c := Nat.mul_le_mul_right (b.T i n) ca
  have low : b.S*M ≤ b.D * b.T i n := by omega
  have a := Nat.mul_le_mul_right (b.T i n) (show 1 ≤ b.c i from p)
  rw [one_mul] at a
  have high : b.T i n ≤ 10 * (b.S*M) := by omega
  have lp := endpoint b (show 0 < M by have := Forms.large big;omega)
  have lr : X b M ≤ (b.T i n:ℝ) := by
    rw [X,div_le_iff₀ dr,mul_comm (b.T i n:ℝ)]
    exact_mod_cast low
  have hr : (b.T i n:ℝ) ≤ 10 * b.D * X b M := by
    rw [X,show 10 * b.D * ((b.S:ℝ) * M / b.D) = 10*(b.S*M:ℝ) by field_simp]
    exact_mod_cast high
  have lt := log_le_log (lp.trans_le lr) hr
  rw [log_mul (by positivity) lp.ne'] at lt
  change _ ≤ log (10*(b.D:ℝ))+V b M at lt
  have vp := logPower b big
  have budget := (div_le_iff₀ vp).mp (relative b big)
  refine ⟨log_le_log lp lr, (div_le_iff₀ vp).mpr ?_⟩
  linarith only [budget,lt]

#print axioms grow
#print axioms denominator
#print axioms endpoint
#print axioms multiplier
#print axioms bigD
#print axioms half
#print axioms logPower
#print axioms tower
#print axioms divisorCost
#print axioms relative
#print axioms forms
end Gap287.G41.Length
