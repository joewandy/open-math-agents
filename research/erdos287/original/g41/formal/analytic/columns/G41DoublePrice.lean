import G41DoublePrepared
import G41DoublePeelCost

/-! Remove the first rational fraction uniformly on the signed sum.
No denominator bound other than positivity is imposed on the reduced
short variable in this step. -/
noncomputable section
namespace Gap287.G41.Double
open Finset MeasureTheory Erdos287 Erdos287.PairPrimeMoment Erdos287.RatioAverage
open scoped Classical SchwartzMap FourierTransform
attribute [local instance] lcmNeZero
set_option maxHeartbeats 1800000

universe u v
variable {I : Type u} {J : Type v} {w : Window} {f : Family I J}
  {D F H U N Rc : ℕ} {P S R B ε κ : ℝ} {β γ : ℕ → ℂ}

variable {W : ℝ} {α : ℤ}

def projectedSum (w : Window) (f : Family I J) (D N : ℕ) (W : ℝ) (α : ℤ) (β : ℕ → ℂ) :=
  f.collect (peeledMoving w D N W α β)

def smallCost (P R B W : ℝ) (D : ℕ) (α : ℤ) :=
  8*Real.pi * P^8 * |(α:ℝ)| * B^2 * ((D:ℝ)*W/R)^2

namespace Layout
variable (g : Layout w f D F H U P S R)
include g

theorem price (wp : 0 < W) (α : ℤ) (bd : ∀ n ∈ Icc 1 N, ‖β n‖ ≤ B) :
    ‖spectral w f D N W β - projectedSum w f D N W α β‖ ≤
      reference N w.M S * smallCost P R B W D α := by
  have sp := g.spos
  have pp := g.p0
  have rp := g.rpos
  have mp := w.mp
  have u := g.upper
  have a : (f.indices.card:ℝ) ≤ S*P * (P*(P*R))^2 := g.card.trans (by gcongr)
  have c := fee0 mp.le pp S R W D α
  unfold spectral projectedSum Family.collect
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ S*P*(P*(P*R))^2 * (P^2 * (2*((N:ℝ)^2*B^2*fee w.M P S R W D α))) := by
      apply sumCap a (by positivity)
      intro i hi
      rw [← mul_sub,norm_mul]
      exact mul_le_mul (g.factor hi) (g.peelMovingCost wp hi α bd)
        (norm_nonneg _) (sq_nonneg _)
    _ = _ := by
      unfold reference smallCost fee
      field_simp
      ring

theorem ofProjectedSum (s : Short F Rc H U N P B ε κ β γ) (ln : 1+Real.log N ≤ P)
    (c : Cutoff w f W) (A : Targets g) (h : Hits w f N P β)
    (b : I → ℕ → ℂ) (on : ∀ i ∈ f.outside, ∀ u ∈ Icc 0 w.Y, b i u ≠ 0 → w.ψ u = 1)
    {Λ Z : ℝ} (energy : f.energy w b ≤ w.M*S*Λ)
    (nonzero : ‖projectedSum w f D N W α β‖ ≤ reference N w.M S * Z) :
    ‖f.weighted w N β b‖ ^ 2 ≤
      (w.M*N)^2 * (Λ * (Z + smallCost P R B W D α + relative D N Rc H w.M P S R B ε κ)) := by
  apply g.ofSpectrum s ln c A h b on energy
  have tr := norm_add_le (projectedSum w f D N W α β)
    (spectral w f D N W β - projectedSum w f D N W α β)
  rw [show projectedSum w f D N W α β + (spectral w f D N W β - projectedSum w f D N W α β)
    = spectral w f D N W β by abel] at tr
  rw [mul_add]
  exact tr.trans (add_le_add nonzero (g.price c.hp α s.bounded))
end Layout

open Real
namespace Rates
variable {v₀ : ℝ}

theorem factorBound (v : Height v₀) (a : |(α:ℝ)| ≤ exp (v₀^(0.1:ℝ))) :
    16*Real.pi * weights v₀^8 * |(α:ℝ)| * cutoff v₀^3 * (discard v₀:ℝ)^2 ≤
      tolerance v₀^2 := by
  let e := exp (v₀^(0.1:ℝ))
  have h := hierarchy v
  have p := pos v
  have t := rpow_pos_of_pos p (0.038:ℝ)
  have u : 1 ≤ v₀^(0.038:ℝ) := one_le_rpow v.one (by norm_num)
  have q : 16*Real.pi ≤ e := by
    apply le_trans _ (Real.add_one_le_exp _)
    linarith only [Real.pi_le_four,h.1,h.2.1,h.2.2.1,u]
  have f : weights v₀ ≤ e := exp_le_exp.mpr (by linarith only [h.1,h.2.1,h.2.2.1,t])
  have b : cutoff v₀ ≤ e := exp_le_exp.mpr (by linarith only [h.2.1,h.2.2.1,h.1,t])
  have d : (discard v₀:ℝ) ≤ e :=
    (Nat.floor_le (exp_pos _).le).trans (exp_le_exp.mpr h.2.2.1)
  have ep : 0 < e := exp_pos _
  have wp := zero_lt_one.trans_le (weightOne v)
  have bp := zero_lt_one.trans_le (cutoffOne v)
  calc
    _ ≤ e * e^8 * e * e^3 * e^2 := by gcongr
    _ = e^15 := by ring
    _ ≤ _ := by
      unfold e tolerance
      rw [← exp_nat_mul,← exp_nat_mul,exp_le_exp]
      push_cast
      linarith only [h.2.2.2.1,h.2.2.2.2,p]

theorem small (v : Height v₀) (a : |(α:ℝ)| ≤ exp (v₀^(0.1:ℝ)))
    (rp : 0 < R) (wp : 0 < W) (wt : W * tolerance v₀ ≤ R) :
    smallCost (weights v₀) R (cutoff v₀) W (discard v₀) α ≤ 1/(2*cutoff v₀) := by
  have bp := zero_lt_one.trans_le (cutoffOne v)
  have tp : 0 < tolerance v₀ := exp_pos _
  have x := (mul_le_mul_of_nonneg_right (factorBound v a) (sq_nonneg W)).trans
    (show tolerance v₀^2*W^2 ≤ R^2 from by
      rw [mul_comm,← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg wp.le tp.le) wt _)
  unfold smallCost
  rw [div_pow,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact le_trans (le_of_eq (by ring)) x

theorem projectedResult (v : Height v₀) (g : layout w f v₀ S R F U)
    (s : prepared v₀ S F U N γ)
    (sn : S*tolerance v₀ ≤ N) (qm : S*R*tolerance v₀ ≤ w.M) (nl : log N ≤ 2*v₀)
    (c : Cutoff w f W) (A : Targets g)
    (h : Hits w f N (weights v₀) (truncate (cutoff v₀) γ))
    (b : I → ℕ → ℂ) (on : ∀ i ∈ f.outside, ∀ u ∈ Icc 0 w.Y, b i u ≠ 0 → w.ψ u = 1)
    (e : ∀ i ∈ f.outside, (∑ u ∈ Icc 0 w.Y, ‖b i u‖ ^ 2) ≤ w.M*weights v₀)
    (a : |(α:ℝ)| ≤ exp (v₀^(0.1:ℝ))) (wt : W * tolerance v₀ ≤ R)
    (nonzero : ‖projectedSum w f (discard v₀) N W α (truncate (cutoff v₀) γ)‖ ≤
      reference N w.M S * (1/(2*cutoff v₀))) :
    ‖f.weighted w N (truncate (cutoff v₀) γ) b‖ ≤
      w.M*N*(Real.sqrt (Real.sqrt (cutoff v₀)))⁻¹ := by
  apply result v g s sn qm nl c A h b on e
  let X := spectral w f (discard v₀) N W (truncate (cutoff v₀) γ)
  let Y := projectedSum w f (discard v₀) N W α (truncate (cutoff v₀) γ)
  have t := norm_add_le Y (X-Y)
  rw [show Y+(X-Y)=X by abel] at t
  have k := g.price c.hp α s.bounded
  have p : 0 ≤ reference N w.M S :=
    div_nonneg (mul_nonneg w.mp.le (sq_nonneg _)) g.spos.le
  apply (t.trans (add_le_add nonzero (k.trans (mul_le_mul_of_nonneg_left
    (small v a g.rpos c.hp wt) p)))).trans_eq
  have cp := zero_lt_one.trans_le (cutoffOne v)
  field_simp
  ring

#print axioms Layout.price
#print axioms Layout.ofProjectedSum
#print axioms projectedResult
end Rates
end Gap287.G41.Double
