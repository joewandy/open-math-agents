import G41ShortRows
import G41SquareCost

/-! Pay for repeated large divisors on the actual progression. Keep
the upper product endpoint and the lower roughness threshold separate. -/
noncomputable section
namespace Gap287.G41.Switched
open Finset Real Setup Length
open ArithmeticFunction (vonMangoldt vonMangoldt_le_log vonMangoldt_nonneg)
set_option maxHeartbeats 2800000

variable {b : Forms} {v M i j n : ℕ}

private lemma extra (b : Forms) : 0.000001/(b.k:ℝ) ≤ 0.0000000001 := by
  have k := (Rate.logs b.size).2.2
  rw [div_le_iff₀ (by linarith only [k] : 0 < (b.k:ℝ))]
  linarith only [k]

theorem actualInterval (hi : i ∈ range b.k) (hn : n ∈ b.sample M) :
    (b.T i n:ℝ) ∈ Set.Ioc (x b M i 2.997) (x b M i 2.999) :=
  (atCoordinate b hi).mpr ((progression b).mp hn).2

variable (s : Genuine b v) (big : Family.threshold (Family.exponent 4083 4079) ≤ M)
include big

theorem endRange (hi : i ∈ range b.k) {c : ℝ} (l : 1 ≤ c) (u : c ≤ 3) :
    0 < x b M i c ∧ V b M ≤ log (x b M i c) ∧
      log (x b M i c) ≤ (1+0.0000000001)*V b M := by
  have xp := endpoint b (show 0 < M by have := Forms.large big; omega)
  have dp : (0:ℝ) < b.D := Nat.cast_pos.mpr (denominator b)
  obtain ⟨a,d⟩ := endpointBounds b big hi l u
  have p := xp.trans_le a
  have top := log_le_log p d
  rw [log_mul (by positivity) xp.ne'] at top
  change _ ≤ log (10*(b.D:ℝ)) + V b M at top
  have q := (div_le_iff₀ (logPower b big)).mp ((relative b big).trans (extra b))
  exact ⟨p,log_le_log xp a,by linarith only [top,q]⟩

theorem sampleRange (hi : i ∈ range b.k) (hn : n ∈ b.sample M) :
    V b M ≤ log (b.T i n:ℝ) ∧ log (b.T i n:ℝ) ≤ (1+0.0000000001)*V b M := by
  obtain ⟨a,d⟩ := forms b big hi hn
  exact ⟨a,(div_le_iff₀ (logPower b big)).mp (d.trans (add_le_add le_rfl (extra b)))⟩

theorem basePointwise (hi : i ∈ range b.k) (E : Finset ℕ) (hn : n ∈ b.sample M) :
    let a := Progression.data M s
    Test.base a.test a.v (a.unmarked E) i n ≤ 2 * exp (-0.971 * V b M) := by
  have vp := logPower b big
  have h : vonMangoldt (b.T i n) / V b M ≤ 2 := by
    apply (div_le_iff₀ vp).mpr
    apply vonMangoldt_le_log.trans
    linarith only [vp,(sampleRange big hi hn).2]
  rw [mul_comm 2]
  exact mul_le_mul (normalizedPointwise s big E n) h
    (div_nonneg vonMangoldt_nonneg vp.le) (exp_pos _).le

include s in
/-- Reserve half the requested budget for the independent replacement
of the first von Mangoldt weight by its restriction to primes. -/
theorem payTail {q : ℝ} (hq : q ≤ exp (0.95*V b M)) :
    (2:ℝ)^19 * exp (-0.971*V b M) * q ≤
      0.000000005 * (Progression.data M s).d^2 := by
  apply (mul_le_mul_of_nonneg_left hq (by positivity :
    0 ≤ (2:ℝ)^19 * exp (-0.971*V b M))).trans
  apply le_trans (b := exp (-0.01*V b M))
  · rw [← log_le_log_iff (by positivity) (exp_pos _),log_mul (by positivity) (exp_pos _).ne',
      log_mul (by positivity) (exp_pos _).ne',log_pow,log_exp,log_exp,log_exp]
    push_cast
    linarith only [Rounding.large b big,log_two_lt_d9]
  apply (Rounding.tiny b big).trans
  have d := (Progression.rate s big).1
  have kp : (0:ℝ) < b.k := by linarith only [(Rate.logs b.size).2.2]
  have m := one_le_pow₀ (n := 2)
    (show 1 ≤ (b.k:ℝ)*(Progression.data M s).d by linarith only [d])
  rw [mul_pow] at m
  rw [div_le_iff₀ (by positivity)]
  linarith only [m]

include s in
theorem smallWeightSquares (hj : j ∈ range b.k) (W : ℕ → ℝ)
    (cap : ∀ n ∈ b.sample M, W n ≤ 2*exp (-0.971*V b M)) :
    squares (b.sample M) W (b.T j) (V b M) (x b M j 2.999) ≤
      0.000000005 * (Progression.data M s).d^2 := by
  obtain ⟨lp,_,_⟩ := endRange big hj (c := 2.997) (by norm_num) (by norm_num)
  obtain ⟨rp,_,top⟩ := endRange big hj (c := 2.999) (by norm_num) (by norm_num)
  have vp := logPower b big
  have cut (n : ℕ) (hn : n ∈ b.sample M) : 0 < b.T j n ∧ (b.T j n:ℝ) ≤ x b M j 2.999 := by
    obtain ⟨l,u⟩ := actualInterval hj hn
    exact ⟨Nat.cast_pos.mp (lp.trans l),u⟩
  have q : x b M j 2.999 * exp (-(V b M*4/68)) ≤ exp (0.95*V b M) := by
    rw [← log_le_iff_le_exp (by positivity),log_mul rp.ne' (exp_pos _).ne',log_exp]
    linarith only [top,vp]
  apply (squareDecay vp rp.le cut (increasing b hj).injective.injOn (by positivity) cap).trans
  apply le_trans _ (payTail s big q)
  exact le_of_eq (by ring)

theorem actualSquares (hi : i ∈ range b.k) (hj : j ∈ range b.k) :
    let a := Progression.data M s
    squares a.test.nodes (Test.base a.test a.v (a.unmarked {i,j}) i) (a.test.T j) a.v
      (x b M j 2.999) ≤ 0.00000001 * a.d^2 := by
  let a := Progression.data M s
  apply (smallWeightSquares s big hj (Test.base a.test a.v (a.unmarked {i,j}) i)
    (fun _ hn => basePointwise s big hi _ hn)).trans
  exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)

theorem actualSwitch (hi : i ∈ range b.k) (hj : j ∈ range b.k) :
    let a := Progression.data M s
    Test.upper a.test a.v (a.unmarked {i,j}) i j Test.reverse ≤
      products a.test.nodes (Test.base a.test a.v (a.unmarked {i,j}) i) (a.test.T j)
        a.v (x b M j 2.997) (x b M j 2.999) + 0.00000001*a.d^2 := by
  let a := Progression.data M s
  obtain ⟨lp,lo,_⟩ := endRange big hj (c := 2.997) (by norm_num) (by norm_num)
  obtain ⟨_,_,top⟩ := endRange big hj (c := 2.999) (by norm_num) (by norm_num)
  apply (switchedUpper a.test (a.unmarked {i,j}) i j (logPower b big)
    lp lo top (fun _ hn => actualInterval hj hn)).trans
  exact add_le_add le_rfl (actualSquares s big hi hj)

#print axioms actualInterval
#print axioms endRange
#print axioms sampleRange
#print axioms basePointwise
#print axioms payTail
#print axioms smallWeightSquares
#print axioms actualSquares
#print axioms actualSwitch
end Gap287.G41.Switched
