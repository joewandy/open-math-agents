import G41PanelReady
import G41DoubleScalar

noncomputable section G41DetectScalar

/-! Combine the scalar bound of the first square with the signed bound
of the second. X in this file always denotes the large endpoint. The
exterior count is denoted by E. All logarithms use actual sizes. -/
namespace Gap287.G41.Detector.Sheet
open Double Double.Rates Invoice Chart Finset Real
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

variable {X E Q Q₀ Y L V K A A₀ R M S : ℝ} {k N : ℕ} {o : Bars (log X)}

structure Geometry (o : Bars (log X)) (S R M : ℝ) (N : ℕ) : Prop where
  sp : 0 < S
  rp : 0 < R
  mp : 0 < M
  np : 0 < N
  ht : log S+2*log R-log M ≤ o.B+o.X-0.95*log X+gap (log X)
  nr : o.NR ≤ log N+log R-o.ε+gap (log X)

/-- The actual multiplicities can be far smaller. The choice of
upper bounds here avoids exact integer rounding assumptions. -/
structure Exterior (o : Bars (log X)) (R E Q Q₀ Y L V K A A₀ : ℝ) : Prop where
  e : 0 < E
  q : 0 < Q
  low : 0 < Q₀
  y : 0 < Y
  l : 0 < L
  v : 0 < V
  k : 0 < K
  a : 0 < A
  min : 0 < A₀
  occurrences : log E ≤ 2*log R-(o.a+o.b)+Bars.margin (log X)
  common : log Q-log Q₀ ≤ Bars.margin (log X)
  aux : log Y ≤ 2*o.ε+Bars.margin (log X)
  labels : log L ≤ Bars.margin (log X)
  divisors : log V ≤ Bars.margin (log X)
  multiplier : log K ≤ Bars.margin (log X)
  high : log A ≤ o.a+o.b+Bars.margin (log X)
  lower : o.a+o.b-Bars.margin (log X) ≤ log A₀

variable (t : Invoice.Scale k X) (g : Geometry o S R M N)
    (p : Exterior o R E Q Q₀ Y L V K A A₀)

include t g in
theorem inflow : Allowed o (Rates.height (log X) S R M) := by
  have u := g.sp
  have v := g.rp
  have h := g.mp
  unfold Allowed Rates.height Bars.margin
  simp (disch := positivity) only [Real.log_mul,Real.log_pow,Real.log_exp,Real.log_div]
  push_cast
  have j := g.ht
  unfold gap at j
  linarith only [j,t.huge,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

include t in
theorem horizon : Rates.Height (log X) := by
  have h := Real.log_le_log (pow_pos (by norm_num) _) t.start
  rw [Real.log_pow] at h
  push_cast at h
  have m : (2:ℝ)^k ≤ log X := by
    have y := t.kp
    have a := Nat.le_self_pow (by decide : 2 ≠ 0) k
    have z : (2:ℝ)^(k+1) ≤ 2^(3*k^2) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_succ] at z
    exact (show (2:ℝ)^k ≤ 2^(3*k^2) * log 2 from
      calc
        _ ≤ 2^(3*k^2)*(1/2:ℝ) := by linarith only [z]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (by linarith only [Real.log_two_gt_d9]) (by positivity)).trans h
  have p := Real.log_le_log (pow_pos (by norm_num) _) m
  rw [Real.log_pow] at p
  have q : (10:ℝ)^60 ≤ k := by exact_mod_cast t.kp
  exact ⟨by linarith only [t.huge],by nlinarith only [q,p,Real.log_two_gt_d9]⟩

include t in
theorem drift : smoothScale (log X) ≤ small X^2 := by
  apply (Rates.allowanceBoth (horizon t)).2.trans
  unfold Rates.allowance
  rw [← Real.log_le_log_iff (exp_pos _) (pow_pos t.sp _),
    Real.log_exp,Real.log_pow,t.log_small]
  push_cast
  unfold eta
  linarith [t.huge]

theorem logarithms {v : ℝ} (a : Rates.Height v) :
    log (weights v) ≤ v/10^24 ∧ log (cutoff v) ≤ v/10^24 ∧
    log (discard v) ≤ v/10^24 ∧ log (1+log (discard v)) ≤ v/10^24 := by
  have u := Rates.tinyLog a
  have w := Real.rpow_le_rpow_of_exponent_le a.one
    (by norm_num : (0.038:ℝ) ≤ 0.07)
  have c := Real.rpow_le_rpow_of_exponent_le a.one
    (by norm_num : (0.045:ℝ) ≤ 0.07)
  have z : 0 < (discard v:ℝ) := Nat.cast_pos.mpr (Rates.divisorPos a)
  have y : log (discard v) ≤ v^(0.07:ℝ) := by
    apply (Real.log_le_log z (show (discard v:ℝ) ≤ exp (v^(0.07:ℝ)) from
      Nat.floor_le (exp_pos _).le)).trans
    rw [log_exp]
  have d := Real.log_nonneg (show (1:ℝ) ≤ discard v by exact_mod_cast Rates.divisorPos a)
  have h := Real.log_le_sub_one_of_pos (show 0 < 1+log (discard v) by linarith)
  rw [Rates.weights,cutoff,Real.log_exp,Real.log_exp]
  have p := a.one
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

include t g p in
theorem charge :
    panelCharge (weights (log X)) (cutoff (log X)) E Q Y L V K A
      (globalCost o Q₀ A₀) (Rates.allowance (log X)) (discard (log X)) ≤ R^4*(N:ℝ)^2 := by
  have h := horizon t
  obtain ⟨a,b,c,d⟩ := logarithms h
  have d₀ : 1 ≤ (discard (log X):ℝ) := by exact_mod_cast Rates.divisorPos h
  have d₁ := zero_lt_one.trans_le d₀
  have d₂ := Real.log_nonneg d₀
  have y := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 32)
  have z := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 6)
  obtain ⟨ep,qp,lp,yp,Lp,Vp,kp,ap,mp,u,w,i,j,r,l,s,f⟩ := p
  have x := t.sp
  have R₁ := g.rp
  have N₁ : (0:ℝ) < N := Nat.cast_pos.mpr g.np
  have ha : 0 < weights (log X) := exp_pos _
  have hb : 0 < cutoff (log X) := exp_pos _
  unfold panelCharge globalCost Face.fee Rates.allowance
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  simp (disch := positivity) only [Real.log_mul,Real.log_div,Real.log_pow,Real.log_exp,t.log_small]
  push_cast
  have nr := g.nr
  unfold gap at nr
  unfold eta
  unfold Bars.margin at u w i j r l s f ⊢
  linarith only [a,b,c,d,y,z,u,w,i,j,r,l,s,f,nr,t.huge]

end Gap287.G41.Detector.Sheet
end G41DetectScalar
