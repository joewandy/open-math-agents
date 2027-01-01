import G41Small

/-! A common upper bound for the weighted discrepancies at every
integer endpoint used in the finite summation by parts. -/
noncomputable section
namespace Gap287.G41.Short
open Finset Real Marked
open scoped Classical
set_option maxHeartbeats 1800000

variable (b : Forms) {M : ℕ} (big : Family.threshold (Family.exponent 4083 4079) ≤ M)
include big

theorem firstHeight {x : ℝ} (cut : 0.056 * Length.V b M ≤ log x) :
    Height b.k (log x) := by
  have vp := Length.logPower b big
  have kp : (2:ℝ) ≤ b.k := by exact_mod_cast b.kLower
  have kp2 : (1:ℝ) ≤ (b.k:ℝ)^2 := one_le_pow₀ (by linarith only [kp])
  have lv := log_lt_log (by positivity) (Setup.towerV b big)
  rw [log_pow] at lv
  push_cast at lv
  have v : 6000 * 4083 * (b.k:ℝ)^2 + 20 < log (Length.V b M) := by
    linarith only [lv,kp2,mul_le_mul_of_nonneg_left log_two_gt_d9.le (sq_nonneg (b.k:ℝ))]
  have lp : 1 ≤ log x := by linarith only [cut,log_le_self vp.le,v,kp2]
  have step : log (Length.V b M) ≤ log 20 + log (log x) := by
    rw [← log_mul (by norm_num) (zero_lt_one.trans_le lp).ne']
    exact log_le_log vp (by linarith only [cut,vp])
  exact ⟨kp,lp,by linarith only [v,step,log_le_self (by norm_num : (0:ℝ) ≤ 20)]⟩

theorem firstEndpoint (bv : BV.Input) {x u : ℝ} (xp : 0 < x) (xu : x ≤ u)
    (cut : 0.056 * Length.V b M ≤ log x) :
    ∃ E : ℕ → ℝ, (∀ q ∈ small (Length.V b M), 0 ≤ E q ∧ ∀ r : ℕ, r.Coprime q →
      |prior theta q r x - x/(q.totient:ℝ)| ≤ E q) ∧
      ∑ q ∈ small (Length.V b M), loss b.k q * E q ≤ pay (Length.V b M) * u / 4 := by
  have h := firstHeight b big cut
  have vp := Length.logPower b big
  have lp := zero_lt_one.trans_le h.vp
  obtain ⟨E,ctl,cost⟩ := Endpoint.weighted h xp (BV.fromHeight bv xp h) 1
  have sub : small (Length.V b M) ⊆ moduli 1 x := by
    intro q hq
    obtain ⟨qp,qu⟩ := mem_Icc.mp hq
    exact memModuli.mpr ⟨⟨qp,(Nat.le_floor_iff (exp_pos _).le).mp qu |>.trans
      (exp_le_exp.mpr (by linarith only [cut,vp]))⟩,Or.inl rfl⟩
  have factor : (Length.V b M)^(0.1:ℝ) ≤ 20 * (log x)^(0.1:ℝ) := by
    calc
      _ ≤ (20 * log x)^(0.1:ℝ) :=
        rpow_le_rpow vp.le (by linarith only [vp,cut]) (by norm_num)
      _ ≤ _ := by
        rw [mul_rpow (by norm_num : (0:ℝ) ≤ 20) lp.le]
        exact mul_le_mul_of_nonneg_right (rpow_le_self_of_one_le (by norm_num) (by norm_num))
          (by positivity)
  refine ⟨E,fun q hq => ctl q (sub hq),?_⟩
  apply (sum_le_sum_of_subset_of_nonneg sub
    (fun q hq _ => mul_nonneg (show 0 ≤ loss b.k q by unfold loss;positivity) (ctl q hq).1)).trans (cost.trans ?_)
  calc
    allowance x ≤ u * exp (-0.01 * (Length.V b M)^(0.1:ℝ)) :=
      mul_le_mul xu (exp_le_exp.mpr (by linarith only [factor])) (exp_pos _).le (xp.trans_le xu).le
    _ ≤ _ := by
      unfold pay
      linarith only [mul_pos (xp.trans_le xu) (exp_pos (-0.01 * (Length.V b M)^(0.1:ℝ)))]

#print axioms firstHeight
#print axioms firstEndpoint
end Gap287.G41.Short
