import G41Small

/-! Weighted sums over complete moduli up to the cutoff. Here the direct
weights use von Mangoldt throughout. No term for a power of a prime is removed. -/
noncomputable section
namespace Gap287.G41.Short
open Finset Real Setup Length
set_option maxHeartbeats 2600000

variable {b : Forms} {k M i : ℕ} {x U : ℝ}

theorem primeAverage (bv : BV.Input) (h : Marked.Height k (log x)) (xp : 0 < x) :
    Average k (Marked.moduli 1 x) ArithmeticFunction.vonMangoldt x x
      (Marked.allowance x) := by
  obtain ⟨E,C,S⟩ := BV.fromHeight bv xp h
  refine ⟨E,C,?_⟩
  calc
    _ ≤ ∑ q ∈ Marked.moduli 1 x, x^(0.00005:ℝ) * E q := sum_le_sum fun _ hq =>
      mul_le_mul_of_nonneg_right (Endpoint.weight h xp hq) (C _ hq).1
    _ = x^(0.00005:ℝ) * ∑ q ∈ Marked.moduli 1 x, E q := (mul_sum ..).symm
    _ ≤ x^(0.00005:ℝ) * (20000000000000 * (1+log x)^8 * x^(1-0.0005:ℝ)) := by
      refine mul_le_mul_of_nonneg_left (S.trans ?_) (by positivity)
      have := h.vp
      gcongr
      norm_num
    _ ≤ _ := Endpoint.reserve h xp

theorem primeFits (h : Marked.Height k (log x)) (xp : 0 < x) :
    Marked.allowance x ≤ Error.loss x := by
  have big := h.large
  have a := rpow_le_rpow_of_exponent_le h.vp (by norm_num : (0.005:ℝ) ≤ 0.01)
  have b := rpow_le_rpow_of_exponent_le h.vp (by norm_num : (0.01:ℝ) ≤ 0.05)
  have d : (log x)^(0.1:ℝ) = ((log x)^(0.05:ℝ))^2 := by
    rw [sq,← rpow_add (by linarith only [h.vp])]
    norm_num
  unfold Marked.allowance Error.loss
  apply mul_le_mul_of_nonneg_left _ xp.le
  rw [exp_le_exp,d]
  nlinarith only [a,b,big]

theorem slotFits (h : Marked.Height k U) (xp : 0 < x) (lx : 1 ≤ log x)
    (u : log x ≤ 2*U) :
    pay U*x*(2+U)^17 ≤ Error.loss x := by
  have vp := zero_lt_one.trans_le h.vp
  have p := rpow_pos_of_pos vp (0.005:ℝ)
  have a : log U ≤ 200*U^(0.005:ℝ) := by
    have b := log_le_self p.le
    rw [log_rpow vp] at b
    linarith only [b]
  have z : log (2+U) ≤ 3+200*U^(0.005:ℝ) := by
    apply (log_le_log (by positivity) (show 2+U ≤ 3*U by linarith only [h.vp])).trans
    rw [log_mul (by norm_num) vp.ne']
    exact add_le_add (log_le_self (by norm_num)) a
  have t : (log x)^(0.01:ℝ) ≤ 2*(U^(0.005:ℝ))^2 := by
    apply (rpow_le_rpow (by linarith only [lx]) u (by norm_num : (0:ℝ) ≤ 0.01)).trans
    rw [mul_rpow (by norm_num) vp.le,sq,← rpow_add vp,
      show (0.005:ℝ)+0.005 = 0.01 by norm_num]
    exact mul_le_mul_of_nonneg_right (rpow_le_self_of_one_le (by norm_num) (by norm_num))
      (by positivity)
  unfold pay Error.loss
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_mul (by positivity) xp.ne',log_mul (by norm_num) (by positivity),
    log_mul xp.ne' (by positivity),log_exp,log_exp]
  push_cast
  nlinarith only [z,t,h.large,h.pay,log_le_self (by norm_num : (0:ℝ) ≤ 100)]

variable (b : Forms) (big : Family.threshold (Family.exponent 4083 4079) ≤ M)
variable (hi : i ∈ range b.k)
include big hi

theorem sizes {t : ℝ} (l : 1 ≤ t) (u : t ≤ 3) :
    0 < Setup.x b M i t ∧ 1 ≤ log (Setup.x b M i t) ∧ log (Setup.x b M i t) ≤ 2*V b M := by
  have xp := endpoint b (show 0 < M by have := Forms.large big;omega)
  obtain ⟨lo,up⟩ := endpointBounds b big hi l u
  have hp := xp.trans_le lo
  refine ⟨hp,(Marked.endHeight b big hi l u).vp,?_⟩
  apply (log_le_log hp up).trans
  have dp : 0 < (b.D:ℝ) := Nat.cast_pos.mpr (denominator b)
  rw [log_mul (by positivity) xp.ne']
  have le := (workingD b big).le.trans
    (rpow_le_self_of_one_le (Marked.baseHeight b big).vp (by norm_num))
  change _ + V b M ≤ _
  linarith only [le]

omit big hi in
theorem fit {a : Main.Data} (vp : 1 ≤ a.v) (xp : 0 < x) {P : ℝ} (p : P ≤ Error.loss x) :
    3*(P*(1+a.v)^(2*a.b.k)) ≤ Term.allowance a x / 2 := by
  have v := (zero_lt_one.trans_le vp)
  have ep := show 0 < Error.loss x from mul_pos xp (exp_pos _)
  rw [Term.allowance,Error.exterior]
  have mul : 3*P ≤ 10^16*(2*a.v)*Error.loss x/2 := by
    nlinarith only [p,mul_le_mul_of_nonneg_right vp ep.le,ep]
  rw [← mul_assoc 3]
  apply (mul_le_mul_of_nonneg_right mul (show 0 ≤ (1+a.v)^(2*a.b.k) by positivity)).trans
  exact le_of_eq (by ring)

#print axioms primeAverage
#print axioms primeFits
#print axioms slotFits
#print axioms sizes
#print axioms fit
end Gap287.G41.Short
