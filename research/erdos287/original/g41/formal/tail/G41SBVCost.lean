import G41SmallBudget
import Erdos287.WeightedBV.DivisorMean

/-! From an unweighted first absolute moment to a weighted estimate
at the G41 scale. The moment estimate in this file has an explicit
hypothesis on the total error. -/
noncomputable section
namespace Gap287.G41.SBV
open Finset Real
set_option maxHeartbeats 3200000

def reserve (V : ℝ) := ⌊exp (0.005 * V^(0.1:ℝ))⌋₊

variable {k : ℕ} {V x : ℝ}

theorem lowerReserve (h : Marked.Height k V) :
    2 ≤ reserve V ∧ exp (0.005 * V^(0.1:ℝ)) ≤ 2 * (reserve V:ℝ) := by
  have a : 2 ≤ exp (0.005 * V^(0.1:ℝ)) := by
    apply le_trans _ (add_one_le_exp _)
    nlinarith only [h.large,h.pay]
  have b : 2 ≤ reserve V := Nat.le_floor (by simpa using a)
  refine ⟨b,?_⟩
  have c : (2:ℝ) ≤ ↑(reserve V) := by exact_mod_cast b
  have u : exp (0.005 * V^(0.1:ℝ)) < (reserve V:ℝ)+1 := Nat.lt_floor_add_one _
  linarith only [c,u]

theorem parameters (h : Marked.Height k V) (xp : 0 < x)
    (lo : V ≤ Real.log x) (_hi : Real.log x ≤ 2*V) :
    let Q := ⌊x^(0.4995:ℝ)⌋₊
    let R := reserve V
    2 ≤ R ∧ R ≤ Q ∧ (Q:ℝ)^2*(R:ℝ)^2 ≤ x ∧ (R:ℝ)^2 ≤ exp (0.058*V) ∧
    (R:ℝ) ≤ exp (0.027*V) ∧ (R:ℝ)^2*Short.pay V ≤ 100 := by
  intro Q R
  have vp := zero_lt_one.trans_le h.vp
  have r : (R:ℝ) ≤ exp (0.005 * V^(0.1:ℝ)) := Nat.floor_le (by positivity)
  have q : (Q:ℝ) ≤ x^(0.4995:ℝ) := Nat.floor_le (by positivity)
  have r2 : (R:ℝ)^2 ≤ exp (0.01*V^(0.1:ℝ)) := by
    rw [sq, show (0.01:ℝ) = 0.005+0.005 by norm_num,add_mul,exp_add]
    exact mul_self_le_mul_self (by positivity) r
  refine ⟨(lowerReserve h).1, Nat.le_floor (r.trans ?_),?_,r2.trans ?_,r.trans ?_,?_⟩
  · rw [rpow_def_of_pos xp, exp_le_exp]
    linarith only [h.small,lo,vp]
  · apply (mul_le_mul (pow_le_pow_left₀ (by positivity) q 2) r2 (by positivity)
      (by positivity)).trans
    rw [rpow_def_of_pos xp,sq,← exp_add,← exp_add,← exp_log xp]
    rw [log_exp,exp_le_exp]
    linarith only [h.small,lo,vp]
  · rw [exp_le_exp]
    linarith only [h.small,vp]
  · rw [exp_le_exp]
    linarith only [h.small,vp]
  · unfold Short.pay
    refine (mul_le_mul_of_nonneg_right r2 (by positivity : (0:ℝ) ≤
      100 * exp (-0.01 * V^(0.1:ℝ)))).trans ?_
    rw [← mul_assoc,mul_comm (exp _) 100,mul_assoc,← exp_add]
    simp [neg_mul]


private lemma budget (h : Marked.Height k V) (xp : 0 < x) (lo : V ≤ log x)
    (hi : log x ≤ 2*V) {Q : ℕ} (qp : 1 ≤ Q) (hq : (Q:ℝ) ≤ x) :
    (10^50 * (2+2*V)^24 * x / (reserve V:ℝ)) *
    (10^18 * (2+2*V) * x * (1+log Q)^(2^(4*k+3) : ℕ)) ≤ (Error.loss x)^2 := by
  have vp := zero_lt_one.trans_le h.vp
  have rp : 0 < (reserve V:ℝ) := by exact_mod_cast (show 0 < reserve V from
    lt_of_lt_of_le (by decide) (lowerReserve h).1)
  have qo : (1:ℝ) ≤ ↑Q := by exact_mod_cast qp
  have q0 := zero_lt_one.trans_le qo
  have lq := log_nonneg qo
  have u : log Q ≤ 2*V := (log_le_log q0 hq).trans hi
  have p : log V ≤ 200*V^(0.005:ℝ) := by
    have b := log_le_self (rpow_pos_of_pos vp (0.005:ℝ)).le
    rw [log_rpow vp] at b
    linarith only [b]
  have z : log (2+2*V) ≤ 4+200*V^(0.005:ℝ) := by
    apply (log_le_log (by positivity) (show 2+2*V ≤ 4*V by linarith only [h.vp])).trans
    rw [log_mul (by norm_num) vp.ne']
    exact add_le_add (log_le_self (by norm_num)) p
  have e : ↑((2:ℕ)^(4*k+3)) * log (1+log Q) ≤ V^(0.005:ℝ)*(4+200*V^(0.005:ℝ)) := by
    have g := (log_le_log (show 0 < 1+log Q by positivity)
      (show 1+log Q ≤ 2+2*V by linarith only [u])).trans z
    push_cast
    exact mul_le_mul h.loss.le g (log_nonneg (by linarith only [lq])) (by positivity)
  have l : 0.005 * V^(0.1:ℝ) ≤ 2 + log (reserve V) := by
    have t := log_le_log (exp_pos _) (lowerReserve h).2
    rw [log_exp, log_mul (by norm_num) rp.ne'] at t
    exact t.trans (add_le_add (log_le_self (by norm_num)) le_rfl)
  have t : (log x)^(0.01:ℝ) ≤ 2*(V^(0.005:ℝ))^2 := by
    apply (rpow_le_rpow (vp.le.trans lo) hi (by norm_num : (0:ℝ) ≤ 0.01)).trans
    rw [mul_rpow (by norm_num) vp.le,sq,← rpow_add vp,
      show (0.005:ℝ)+0.005 = 0.01 by norm_num]
    exact mul_le_mul_of_nonneg_right (rpow_le_self_of_one_le (by norm_num) (by norm_num))
      (by positivity)
  unfold Error.loss
  rw [← log_le_log_iff (by positivity) (by positivity)]
  repeat' first | rw [log_mul (by positivity) (by positivity)] | rw [log_pow] | rw [log_exp] |
    rw [log_div (by positivity) (by positivity)]
  push_cast at e ⊢
  nlinarith only [e,l,t,z,h.large,h.pay,log_le_self (by norm_num : (0:ℝ) ≤ 10)]


theorem uniformCost {Q : ℕ} (h : Marked.Height k V) (xp : 0 < x)
    (lo : V ≤ log x) (hi : log x ≤ 2*V) (hq : (Q:ℝ) ≤ x)
    (E : ℕ → ℝ)
    (ctrl : ∀ q ∈ Icc 1 Q, 0 ≤ E q ∧ E q ≤ 10^18*(2+2*V)*x/(q.totient:ℝ))
    (raw : ∑ q ∈ Icc 1 Q, E q ≤ 10^50 * (2+2*V)^24 * x / (reserve V:ℝ)) :
    ∑ q ∈ Icc 1 Q, Marked.loss k q * E q ≤ Error.loss x := by
  have vp := zero_lt_one.trans_le h.vp
  have pos : 0 ≤ Error.loss x := (mul_pos xp (exp_pos _)).le
  by_cases qp : 1 ≤ Q
  swap
  · rw [Icc_eq_empty_of_lt (lt_of_not_ge qp),sum_empty]
    exact pos
  let F (q : ℕ) := 10^18*(2+2*V)*x*((q.divisors.card:ℝ)^(4*k+2) / (q.totient:ℝ))
  have fp : ∀ q ∈ Icc 1 Q, 0 ≤ F q := fun q _ => by unfold F; positivity
  have step : ∀ q ∈ Icc 1 Q, (Marked.loss k q * E q)^2 ≤ E q * F q := by
    intro q hq'
    obtain ⟨non,lim⟩ := ctrl q hq'
    calc
      _ = (E q * Marked.loss k q ^ 2) * E q := by ring
      _ ≤ (E q * Marked.loss k q ^ 2) * (10^18*(2+2*V)*x/(q.totient:ℝ)) :=
        mul_le_mul_of_nonneg_left lim (by positivity)
      _ = E q * F q := by
        unfold F Marked.loss
        rw [← pow_mul,show (2*k+1)*2 = 4*k+2 by omega]
        ring
  have f : ∑ q ∈ Icc 1 Q, F q ≤ 10^18*(2+2*V)*x*(1+log Q)^(2^(4*k+3) : ℕ) := by
    unfold F
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left
      (Erdos287.WeightedBV.sum_divisor_pow_div_totient_le (4*k+2) Q) (by positivity)
  have c := sum_sq_le_sum_mul_sum_of_sq_le_mul (Icc 1 Q)
    (fun q hq' => (ctrl q hq').1) fp step
  have b := (c.trans (mul_le_mul raw f (sum_nonneg fp) (by positivity))).trans
    (budget h xp lo hi qp hq)
  exact le_of_sq_le_sq b pos


theorem cost {Q : ℕ} (h : Marked.Height k V) (xp : 0 < x)
    (lo : V ≤ log x) (hi : log x ≤ 2*V) (hq : (Q:ℝ) ≤ x^(0.4995:ℝ))
    (E : ℕ → ℝ)
    (ctrl : ∀ q ∈ Icc 1 Q, 0 ≤ E q ∧ E q ≤ 10^18*x/(q.totient:ℝ))
    (raw : ∑ q ∈ Icc 1 Q, E q ≤ 10^50 * (2+2*V)^24 * x / (reserve V:ℝ)) :
    ∑ q ∈ Icc 1 Q, Marked.loss k q * E q ≤ Error.loss x := by
  have v := zero_lt_one.trans_le h.vp
  have up : (Q:ℝ) ≤ x := hq.trans (rpow_le_self_of_one_le
    ((one_le_exp (v.le.trans lo)).trans (exp_log xp).le) (by norm_num))
  refine uniformCost h xp lo hi up E (fun q hq' => ⟨(ctrl _ hq').1, (ctrl _ hq').2.trans ?_⟩) raw
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [mul_nonneg v.le xp.le, xp]


#print axioms lowerReserve
#print axioms parameters
#print axioms uniformCost
#print axioms cost
end Gap287.G41.SBV
