import G41DoubleApplied
import G41DoubleTaper

/-! Global payment for broadening the sharp Fourier range to a taper.
All costs include the labelled multiplicities and the short dilation. -/
noncomputable section
namespace Gap287.G41.Double
open Finset MeasureTheory Erdos287 Erdos287.PairPrimeMoment Erdos287.RatioAverage
open scoped Classical SchwartzMap FourierTransform
attribute [local instance] lcmNeZero
set_option maxHeartbeats 1800000

universe u v
variable {I : Type u} {J : Type v} {w : Window} {f : Family I J}
  {D F H U N Rc : ℕ} {P S R B ε κ : ℝ} {β γ : ℕ → ℂ}

variable {W : ℝ} {α : ℤ} {ω : ℤ → ℂ}

namespace Layout
variable (g : Layout w f D F H U P S R)
include g

theorem taperPoint (c : Cutoff w f W) (t : Taper W ω)
    {i : Index I J} (hi : i ∈ f.indices) (α : ℤ) (d u v : ℕ) :
    ‖peeledSignal w D W α (f.fst i) (f.snd i) d u v -
      taperedSignal w D W α ω (f.fst i) (f.snd i) d u v‖ ≤ 1/(S*R) := by
  by_cases a : Active D (f.fst i) (f.snd i) d u v
  · have p : 0 < (period (f.fst i) (f.snd i):ℝ) := by exact_mod_cast periodPos _ _
    have l : (f.fst i).q ≤ period (f.fst i) (f.snd i) :=
      Nat.le_of_dvd (periodPos _ _) (Nat.dvd_lcm_left _ _)
    apply ((taperTail w a c.hp c.order t α).trans
      (tailScale w c.hp p (c.periods i hi) c.deriv)).trans
    apply le_trans _ (div_le_div_of_nonneg_left zero_le_one (mul_pos g.spos g.rpos)
      ((g.lowerQ (f.mem.mp hi).1 (f.mem.mp hi).2.1).trans (Nat.cast_le.mpr l)))
    rw [one_div]
    apply le_trans _ (mul_le_of_le_one_right (inv_nonneg.mpr p.le) c.small)
    exact le_of_eq (by ring)
  simp only [peeledSignal,taperedSignal,dite_eq_right a,sub_self,norm_zero]
  exact div_nonneg zero_le_one (mul_pos g.spos g.rpos).le

theorem taperMovingCost (c : Cutoff w f W) (t : Taper W ω) {i : Index I J} (hi : i ∈ f.indices)
    (α : ℤ) (bd : ∀ n ∈ Icc 1 N, ‖β n‖ ≤ B) :
    ‖peeledMoving w D N W α β (f.fst i) (f.snd i) -
      taperedMoving w D N W α ω β (f.fst i) (f.snd i)‖ ≤
      2 * ((N:ℝ)^2 * B^2 * (1/(S*R))) := by
  let C := (1/(S*R))
  have cp : 0 ≤ C := div_nonneg zero_le_one (mul_pos g.spos g.rpos).le
  have bn := sq_nonneg B
  unfold peeledMoving taperedMoving
  simp_rw [← sum_sub_distrib,← mul_sub]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (sumInvSq D)
    (by positivity : 0 ≤ (N:ℝ)^2*B^2*C))
  rw [sum_mul]
  apply sum_le_sum
  intro d hd
  have dp := (mem_Icc.mp hd).1
  have num : ((Icc 1 (N/d)).card:ℝ) ≤ (N:ℝ)/d := by
    simpa using (Nat.cast_div_le (α:=ℝ) (m:=N) (n:=d))
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ (N:ℝ)/d * ((N:ℝ)/d * (B^2*C)) := by
      apply sumCap num (by positivity)
      intro u hu
      apply (norm_sum_le _ _).trans
      apply sumCap num (by positivity)
      intro v hv
      rw [norm_mul,norm_mul,norm_star,pow_two]
      have lu := bd _ (shortIndex hu dp)
      have rv := bd _ (shortIndex hv dp)
      exact mul_le_mul (mul_le_mul lu rv (norm_nonneg _) ((norm_nonneg _).trans lu))
        (g.taperPoint c t hi α d u v) (norm_nonneg _) (mul_self_nonneg _)
    _ = _ := by
      simp only [div_eq_mul_inv,← inv_pow]
      ring


theorem taperPrice (c : Cutoff w f W) (t : Taper W ω)
    (α : ℤ) (bd : ∀ n ∈ Icc 1 N, ‖β n‖ ≤ B) :
    ‖projectedSum w f D N W α β - taperedSum w f D N W α ω β‖ ≤
      reference N w.M S * (2 * P^7 * B^2 * (S*R) / w.M) := by
  have sp := g.spos
  have pp := g.p0
  have rp := g.rpos
  have mp := w.mp
  have u := g.upper
  have a : (f.indices.card:ℝ) ≤ S*P * (P*(P*R))^2 := g.card.trans (by gcongr)
  unfold projectedSum taperedSum Family.collect
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ S*P*(P*(P*R))^2 * (P^2 * (2*((N:ℝ)^2*B^2*(1/(S*R))))) := by
      apply sumCap a (by positivity)
      intro i hi
      rw [← mul_sub,norm_mul]
      exact mul_le_mul (g.factor hi) (g.taperMovingCost c t hi α bd)
        (norm_nonneg _) (sq_nonneg _)
    _ = _ := by
      unfold reference
      field_simp

#print axioms taperPrice
end Layout

namespace Rates
open Real
variable {v₀ M : ℝ}

theorem taperBudget (v : Height v₀) :
    8 * weights v₀ ^ 7 * cutoff v₀ ^ 3 ≤ guard v₀ := by
  have h := hierarchy v
  rw [weights,cutoff,guard,← log_le_log_iff (by positivity) (exp_pos _),
    log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
    log_pow,log_pow,log_exp,log_exp,log_exp]
  push_cast
  linarith only [log_le_self (by norm_num : (0:ℝ) ≤ 8),h.1,h.2.1,h.2.2.1,h.2.2.2.1,
    h.2.2.2.2,large v]

theorem taperCharge (v : Height v₀) (sp : 0 < S) (rp : 0 < R) (mp : 0 < M)
    (qm : S*R*guard v₀ ≤ M) :
    2 * weights v₀^7 * cutoff v₀^2 * (S*R) / M ≤ 1/(4*cutoff v₀) := by
  have bp := zero_lt_one.trans_le (cutoffOne v)
  rw [div_le_div_iff₀ mp (by positivity),one_mul]
  exact le_trans (le_of_eq (by ring))
    ((mul_le_mul_of_nonneg_left (taperBudget v) (mul_pos sp rp).le).trans qm)

theorem ofTaper (v : Height v₀) (g : layout w f v₀ S R F U)
    (c : Cutoff w f W) (t : Taper W ω)
    (s : prepared v₀ S F U N γ) (qm : S*R*guard v₀ ≤ w.M)
    (nonzero : ‖taperedSum w f (discard v₀) N W α ω (truncate (cutoff v₀) γ)‖ ≤
      reference N w.M S * (1/(4*cutoff v₀))) :
    ‖projectedSum w f (discard v₀) N W α (truncate (cutoff v₀) γ)‖ ≤
      reference N w.M S * (1/(2*cutoff v₀)) := by
  let X := projectedSum w f (discard v₀) N W α (truncate (cutoff v₀) γ)
  let Y := taperedSum w f (discard v₀) N W α ω (truncate (cutoff v₀) γ)
  have e := norm_add_le Y (X-Y)
  rw [show Y+(X-Y)=X by abel] at e
  have k := g.taperPrice c t α s.bounded
  have p : 0 ≤ reference N w.M S :=
    div_nonneg (mul_nonneg w.mp.le (sq_nonneg _)) g.spos.le
  apply (e.trans (add_le_add nonzero (k.trans (mul_le_mul_of_nonneg_left
    (taperCharge v g.spos g.rpos w.mp qm) p)))).trans_eq
  have cp := zero_lt_one.trans_le (cutoffOne v)
  field_simp
  ring

#print axioms taperBudget
#print axioms ofTaper
end Rates
end Gap287.G41.Double
