import G41MarkHeight
import G41MarkAggregate
import G41Marked

/-! Normalize by the genuine non-integral mass N₀, the ordinary I^k and V.
Each endpoint discrepancy pays half the common error. -/
noncomputable section
namespace Gap287.G41.Marked
open Finset Real Setup Length Rounding Gap287.G41.Polynomial
set_option maxHeartbeats 2200000

variable {b : Forms} {i v M : ℕ} {L U : ℕ → ℝ}
variable (s : Genuine b v) (big : Family.threshold (Family.exponent 4083 4079) ≤ M)
variable (hi : i ∈ range b.k)
include s big hi

theorem endError {c : ℝ} (l : 1 ≤ c) (u : c ≤ 3) :
    allowance (x b M i c) ≤ error b.k * Length.mass b M / 2 := by
  have vg := baseHeight b big
  have xp := endpoint b (show 0 < M by have := Forms.large big;omega)
  obtain ⟨xl,xu⟩ := endpointBounds b big hi l u
  have le : V b M ≤ log (x b M i c) := log_le_log xp xl
  have vp := logPower b big
  have wp : (0:ℝ) < b.W := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt s.interval.2)
  have kp : (0:ℝ) < b.k := by linarith only [vg.kp]
  have dp : (0:ℝ) < b.D := Nat.cast_pos.mpr (denominator b)
  have fw : (b.W:ℝ) ≤ F b i := by
    exact_mod_cast Nat.le_mul_of_pos_left b.W (slopeRange b hi).1
  have wheel : log (b.W:ℝ) < V b M ^ (0.005:ℝ) :=
    (log_le_log wp fw).trans_lt ((s.fixedBudget hi).trans (absorbsF b big))
  have high := log_le_log (xp.trans_le xl) xu
  rw [log_mul (by positivity) xp.ne'] at high
  change _ ≤ _ + V b M at high
  have cost : V b M ^ (0.1:ℝ) ≤ (log (x b M i c))^(0.1:ℝ) :=
    rpow_le_rpow vp.le le (by norm_num)
  have pay : 100000*(V b M ^ (0.005:ℝ)) ≤ V b M ^ (0.1:ℝ) := by
    have large := vg.large
    exact (mul_le_mul_of_nonneg_left (le_self_pow₀ (by linarith only [large])
      (by decide : (2:ℕ) ≠ 0)) (by norm_num : (0:ℝ) ≤ 100000)).trans vg.pay.le
  have pos := xp.trans_le xl
  rw [allowance,error,Length.mass,← log_le_log_iff (by positivity) (by positivity),
    log_mul pos.ne' (exp_pos _).ne',log_exp,log_div (by positivity) (by norm_num),
    log_mul (by positivity) (by positivity),log_div (by norm_num) (by positivity),log_one,
    log_mul (by norm_num) (by positivity),log_pow,log_pow,log_div (by positivity) wp.ne',
    log_mul (by norm_num) xp.ne',show (0.002:ℝ) = (500:ℝ)⁻¹ by norm_num,log_inv]
  change _ ≤ (_ + (-log 500 + V b M - log b.W)) - log 2
  push_cast
  linarith only [vg.large,high,workingD b big,wheel,cost,pay,b.kLog,
    log_le_self (by norm_num : (0:ℝ) ≤ 10),log_le_self (by norm_num : (0:ℝ) ≤ 500),
    log_two_lt_d9]


theorem markedNormalized (low : Weighted b.k v (x b M i 2.997) L)
    (top : Weighted b.k v (x b M i 2.999) U) (r : Option ℕ) :
    |(∑ y ∈ b.sample M,
        1/(Length.mass b M * (I b.k (V b M) (b.W.lcm v))^b.k) *
        poly b.k (V b M) (b.W.lcm v) b.T none ∅ y *
        poly b.k (V b M) (b.W.lcm v) b.T r ∅ y *
        (theta (b.T i y)/V b M)) -
      (1/(((b.W.totient:ℝ)/b.W) * V b M)) *
        (Local.model b.k (V b M) (b.W.lcm v) {i} none r /
          (I b.k (V b M) (b.W.lcm v))^b.k)| ≤ error b.k := by
  let d := Length.mass b M * (I b.k (V b M) (b.W.lcm v))^b.k * V b M
  have mp := (exp_pos _).trans_le (lowerMass b big s)
  have vp := logPower b big
  have ip := one_le_pow₀ (n := b.k) (Ipos b.k (b.W.lcm v) vp)
  have le : Length.mass b M ≤ d :=
    (le_mul_of_one_le_right mp.le ip).trans
      (le_mul_of_one_le_right (mul_nonneg mp.le (zero_le_one.trans ip)) (baseHeight b big).vp)
  have dp := mp.trans_le le
  have item (c h t : ℝ) :
      1/(Length.mass b M * (I b.k (V b M) (b.W.lcm v))^b.k) * c * h * (t/V b M) =
        1/d * (t * (c * h)) := by
    simp only [d,div_eq_mul_inv,mul_inv]
    ring
  have ref (z : ℝ) :
      (1/(((b.W.totient:ℝ)/b.W) * V b M)) *
        (z / (I b.k (V b M) (b.W.lcm v))^b.k) = 1/d * (expected b M * z) := by
    simp only [d,expected,div_eq_mul_inv,mul_inv]
    field_simp
  simp only [item]
  rw [← mul_sum,ref,← mul_sub,abs_mul,abs_of_pos (one_div_pos.mpr dp),
    div_mul_eq_mul_div,one_mul,div_le_iff₀ dp]
  apply (rawBound s big hi low top r).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left le (by unfold error;positivity))
  have ub := endError s big hi (c := 2.999) (by norm_num) (by norm_num)
  have lb := endError s big hi (c := 2.997) (by norm_num) (by norm_num)
  linarith only [ub,lb]

theorem atLabel (low : Weighted b.k v (x b M i 2.997) L)
    (top : Weighted b.k v (x b M i 2.999) U) (r : Option ℕ) :
    let a := Progression.data M s
    |(∑ n ∈ a.test.nodes, a.test.w*a.test.P n*base a r n*a.primeWeight i n) -
      (1 / (a.w*a.v)) * (Local.model a.b.k a.v a.R {i} none r / a.I^a.b.k)| ≤
      Rounding.error a.b.k := by
  let R := (Progression.data M s).R
  have e : R = b.W.lcm v := (Progression.actual s M).1
  have w := (Progression.actual s M).2.1
  have t (n : ℕ) : (Progression.data M s).primeWeight i n = theta (b.T i n)/V b M := by
    rw [Main.Data.primeWeight,theta]
    change (if (b.T i n).Prime then log (b.T i n:ℝ)/V b M else 0) = _
    split
    · rfl
    exact (zero_div _).symm
  change |(∑ y ∈ b.sample M,
        1/(Length.mass b M * (I b.k (V b M) R)^b.k) *
        poly b.k (V b M) R b.T none ∅ y * poly b.k (V b M) R b.T r ∅ y *
        (Progression.data M s).primeWeight i y) -
      (1/((Progression.data M s).w * V b M)) *
        (Local.model b.k (V b M) R {i} none r / (I b.k (V b M) R)^b.k)| ≤ error b.k
  simp only [e,w,t]
  exact markedNormalized s big hi low top r

omit hi

theorem transfer (first : ∀ i ∈ range b.k, ∃ L, Weighted b.k v (x b M i 2.997) L)
    (last : ∀ i ∈ range b.k, ∃ U, Weighted b.k v (x b M i 2.999) U) :
    Transfer (Progression.data M s) := by
  refine withScalars ?_ (Progression.harmonics s big)
  intro i hi r
  obtain ⟨_,l⟩ := first i hi
  obtain ⟨_,u⟩ := last i hi
  exact atLabel s big hi l u r

#print axioms endError
#print axioms markedNormalized
#print axioms atLabel
#print axioms transfer
end Gap287.G41.Marked
