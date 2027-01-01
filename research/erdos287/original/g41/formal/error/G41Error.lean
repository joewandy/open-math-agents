import G41MarkNorm

/-! Absorb the endpoint distribution error on the genuine progression.
The proof permits the full exterior cost from the auxiliary expansion
and the dyadic split. It does not assume a distribution estimate. -/
noncomputable section
namespace Gap287.G41.Error
open Real Finset Setup Length Gap287.G41.Polynomial
set_option maxHeartbeats 2400000

def loss (x : ℝ) : ℝ := x * exp (-((log x)^(0.01:ℝ))/4)

def exterior (k : ℕ) (u : ℝ) := (2*u)*(1+u)^(2*k)

/-- The coefficient and dyadic factors together cost at most
exp(u^0.005). This estimate is applied outside the endpoint loss. -/
theorem exteriorBound {k : ℕ} {u : ℝ} (h : Marked.Height k u) :
    1 ≤ exterior k u ∧ log (exterior k u) ≤ u^(0.005:ℝ) := by
  have up := zero_lt_one.trans_le h.vp
  have vp := rpow_pos_of_pos up (0.0025:ℝ)
  have a : log u ≤ 400*u^(0.0025:ℝ) := by
    have m := log_le_self vp.le
    rw [log_rpow up] at m
    linarith only [m]
  have b : 800 + 1600*(k:ℝ) ≤ u^(0.0025:ℝ) := by
    rw [← log_le_log_iff (by positivity) vp,log_rpow up]
    nlinarith only [h.guard,h.kp,log_le_self
      (by positivity : (0:ℝ) ≤ 800 + 1600*(k:ℝ))]
  have c : log (2*u) ≤ 800*u^(0.0025:ℝ) := by
    rw [log_mul (by norm_num) up.ne']
    linarith only [a,b,log_two_lt_d9,Nat.cast_nonneg (α := ℝ) k]
  have d : log (1+u) ≤ 800*u^(0.0025:ℝ) :=
    (log_le_log (by positivity) (show 1+u ≤ 2*u by linarith only [h.vp])).trans c
  unfold exterior
  constructor
  · exact one_le_mul_of_one_le_of_one_le (by linarith only [h.vp])
      (one_le_pow₀ (by linarith only [up]))
  rw [log_mul (by positivity) (by positivity),log_pow,
    show (0.005:ℝ) = 0.0025 + 0.0025 by norm_num,rpow_add up]
  push_cast
  linarith only [c,mul_le_mul_of_nonneg_left d (Nat.cast_nonneg (α := ℝ) k),
    mul_le_mul_of_nonneg_right b vp.le]

theorem sixFactorials : (6:ℝ) * (Nat.factorial 17:ℝ) ≤ 10^16 := by
  norm_num [Nat.factorial]

variable {b : Forms} {i v M : ℕ} {c : ℝ}
variable (s : Genuine b v) (big : Family.threshold (Family.exponent 4083 4079) ≤ M)
variable (hi : i ∈ range b.k)
include s big hi

private theorem massBudget (hc1 : 1 ≤ c) (hc3 : c ≤ 3) :
    exterior b.k (V b M)*loss (x b M i c) ≤
      1/(10^50*(b.k:ℝ)^2)*Length.mass b M := by
  have h := Marked.baseHeight b big
  have ext := exteriorBound h
  have ep := zero_lt_one.trans_le ext.1
  have vp := logPower b big
  have xp := Length.endpoint b (show 0 < M by have := Forms.large big; omega)
  obtain ⟨xl,xu⟩ := endpointBounds b big hi hc1 hc3
  have pos := xp.trans_le xl
  have le : V b M ≤ log (x b M i c) := log_le_log xp xl
  have high := log_le_log pos xu
  have dp := Nat.cast_pos (α := ℝ) |>.mpr (denominator b)
  rw [log_mul (by positivity) xp.ne'] at high
  change _ ≤ _ + V b M at high
  have wp : (0:ℝ) < b.W := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt s.interval.2)
  have kp : (0:ℝ) < b.k := by linarith only [h.kp]
  have fw : (b.W:ℝ) ≤ F b i := by
    exact_mod_cast Nat.le_mul_of_pos_left b.W (slopeRange b hi).1
  have wheel : log (b.W:ℝ) < V b M ^ (0.005:ℝ) :=
    (log_le_log wp fw).trans_lt ((s.fixedBudget hi).trans (absorbsF b big))
  have cost : 100000*(V b M ^ (0.005:ℝ)) ≤ (log (x b M i c))^(0.01:ℝ) := by
    apply le_trans _ (rpow_le_rpow vp.le le (by norm_num : (0:ℝ) ≤ 0.01))
    rw [show (0.01:ℝ) = 0.005+0.005 by norm_num,rpow_add vp]
    exact mul_le_mul_of_nonneg_right h.large.le (rpow_nonneg vp.le _)
  rw [loss,Length.mass,← log_le_log_iff (by positivity) (by positivity),
    log_mul ep.ne' (by positivity),log_mul pos.ne' (exp_pos _).ne',log_exp,
    log_mul (by positivity) (by positivity),log_div (by norm_num) (by positivity),log_one,
    log_mul (by norm_num) (by positivity),log_pow,log_pow,log_div (by positivity) wp.ne',
    log_mul (by norm_num) xp.ne',show (0.002:ℝ) = (500:ℝ)⁻¹ by norm_num,log_inv]
  change _ ≤ _ + (-log 500 + V b M - log b.W)
  push_cast
  linarith only [h.large,high,workingD b big,wheel,cost,ext.2,b.kLog,
    log_le_self (by norm_num : (0:ℝ) ≤ 10),log_le_self (by norm_num : (0:ℝ) ≤ 500)]

theorem endpointExpanded (hc1 : 1 ≤ c) (hc3 : c ≤ 3) :
    let a := Progression.data M s
    a.test.w * (exterior b.k a.v * loss (x b M i c)) ≤ 1/10^50*a.d^2 := by
  let a := Progression.data M s
  have vp := logPower b big
  have mp : 0 < Length.mass b M := (exp_pos _).trans_le (Rounding.lowerMass b big s)
  have one : 1 ≤ a.I^b.k := one_le_pow₀ (Ipos b.k a.R vp)
  have w : a.test.w ≤ 1/Length.mass b M :=
    one_div_le_one_div_of_le mp (le_mul_of_one_le_right mp.le one)
  have nn : 0 ≤ exterior b.k a.v*loss (x b M i c) := by
    have xp := (Length.endpoint b (show 0 < M by have := Forms.large big; omega)).trans_le
      (endpointBounds b big hi hc1 hc3).1
    exact mul_nonneg (zero_le_one.trans (exteriorBound (Marked.baseHeight b big)).1)
      (mul_pos xp (exp_pos _)).le
  apply (mul_le_mul w (massBudget s big hi hc1 hc3) nn (by positivity)).trans
  have d := (Progression.rate s big).1
  have kp : (0:ℝ) < b.k := by linarith only [(Rate.logs b.size).2.2]
  have m := one_le_pow₀ (n := 2) (show 1 ≤ (b.k:ℝ)*a.d by linarith only [d])
  rw [mul_pow] at m
  rw [← mul_assoc,mul_right_comm,one_div_mul_cancel mp.ne',one_mul,div_le_iff₀ (by positivity)]
  linarith only [m]

theorem endpoint (hc1 : 1 ≤ c) (hc3 : c ≤ 3) :
    let a := Progression.data M s
    a.test.w * loss (x b M i c) ≤ 1/10^50*a.d^2 := by
  have xp := (Length.endpoint b (show 0 < M by have := Forms.large big; omega)).trans_le
    (endpointBounds b big hi hc1 hc3).1
  apply le_trans _ (endpointExpanded s big hi hc1 hc3)
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (mul_pos xp (exp_pos _)).le
    (exteriorBound (Marked.baseHeight b big)).1) (Progression.data M s).test.wp

/-- The factor 10^16 covers six copies of 17! at each endpoint. -/
theorem pair :
    let a := Progression.data M s
    a.test.w*(10^16*(loss (x b M i 2.997)+loss (x b M i 2.999))) ≤ 1/10^20*a.d^2 := by
  have lo := endpoint s big hi (c := 2.997) (by norm_num) (by norm_num)
  have up := endpoint s big hi (c := 2.999) (by norm_num) (by norm_num)
  linarith only [lo,up,sq_nonneg (Progression.data M s).d]

theorem pairExpanded :
    let a := Progression.data M s
    a.test.w * (10^16 * exterior b.k a.v *
      (loss (x b M i 2.997) + loss (x b M i 2.999))) ≤ 1/10^20*a.d^2 := by
  have lo := endpointExpanded s big hi (c := 2.997) (by norm_num) (by norm_num)
  have up := endpointExpanded s big hi (c := 2.999) (by norm_num) (by norm_num)
  linarith only [lo,up,sq_nonneg (Progression.data M s).d]

#print axioms exteriorBound
#print axioms sixFactorials
#print axioms endpointExpanded
#print axioms endpoint
#print axioms pair
#print axioms pairExpanded
end Gap287.G41.Error
