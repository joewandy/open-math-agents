import G41ClassicalBudget
import G41ClassicalFixed

/-! Charge the explicit physical bound in the smooth region. The cost
of applying the signed estimate for each q separately is included. -/
noncomputable section
namespace Gap287.G41.Smooth
open Real Finset Erdos287 Erdos287.PairPrimeMoment Gap287.Signed
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3300000
attribute [local irreducible] DICutoff.order

variable {w q ρ s m U D C K M N : ℝ} {r h d : ℕ} {A : ℤ} {f : ℕ+}

abbrev offLog (w q ρ s m : ℝ) := ρ + freqLog q ρ s m + mainLog w q ρ s m / 2
abbrev diagLog (w q ρ s m : ℝ) := ρ + freqLog q ρ s m + s + w - m

theorem Fit.firstLength (p : Fit w q ρ s m r h A U D C K) :
    Upper (C * D * U ^ 2 * (2*(r:ℝ)^2)^2)
      (mainLog w q ρ s m + 10*slack w) := by
  apply (((p.chi.mul p.dhi).mul (p.uhi.pow 2)).mul (p.vcap.pow 2)).widen
  have t : s+(w-m)+2*q+4*ρ ≤ mainLog w q ρ s m := le_max_left _ _
  push_cast
  linarith only [t]

theorem Fit.secondLength (p : Fit w q ρ s m r h A U D C K) :
    Upper (C ^ 2 * D * U * (2*(r:ℝ)^2) * Real.sqrt (2*(r:ℝ)^2))
      (mainLog w q ρ s m + 10*slack w) := by
  apply (((((p.chi.pow 2).mul p.dhi).mul p.uhi).mul p.vcap).mul p.vcap.sqrt).widen
  have t : 2*s+(w-m)+q+3*ρ ≤ mainLog w q ρ s m :=
    (le_max_left _ _).trans (le_max_right _ _)
  push_cast
  unfold slack
  linarith only [t,p.domain.pos]

theorem Fit.ordinary (p : Fit w q ρ s m r h A U D C K) (a : Upper M (slack w)) :
    Upper (ordinaryCap U (2*(r:ℝ)^2) D C K (energyCap K M r h))
      (offLog w q ρ s m + 14*slack w) := by
  have z := p.domain
  have c := z.spectralExponent (10^24) (by norm_num)
  have base := p.guard.base
  have e := p.energy a
  have pair := p.firstLength.plus p.secondLength z.two.le
  have l := (z.logY base).pow 2
  apply (((((c.mul p.small).mul (z.levelFactor base)).mul l).mul pair).mul e).sqrt.widen
  push_cast
  unfold offLog slack
  linarith only [z.pos]

theorem Fit.ends (p : Fit w q ρ s m r h A U D C K) (a : Upper M (slack w)) :
    Upper (endTerms eps (capX w) U (2*(r:ℝ)^2) D (topT r h A) (energyCap K M r h))
      (offLog w q ρ s m + 14*slack w) := by
  have z := p.domain
  have base := p.guard.base
  have e := p.energy a
  have top := (z.logT base.t base.tx).pow 3
  have v := (z.logV base.v base.vx).pow 3
  have coef := z.small (by norm_num : (0:ℝ) ≤ 160000) (by norm_num)
  have front := ((coef.mul (p.dhi.pow 2)).mul p.uhi).mul (z.two.mul p.tcap)
  have a₁ := (((front.mul top).mul v).mul e).sqrt
  have ct := z.small (by norm_num : (0:ℝ) ≤ 100000) (by norm_num)
  have k := z.derivatives DICutoff.order (by norm_num [DICutoff.order])
  have a₂ := ((ct.mul k).mul z.tail).mul e.sqrt
  have t : 2*(w-m)+ρ+freqLog q ρ s m+q ≤ mainLog w q ρ s m :=
    (le_max_right _ _).trans (le_max_right _ _)
  unfold endTerms
  apply Upper.widen (x := offLog w q ρ s m + 13*slack w + slack w)
  · apply Upper.plus _ _ z.two.le
    · apply a₁.widen
      push_cast
      unfold offLog
      linarith only [t]
    apply a₂.widen
    unfold offLog slack
    linarith only [z.pos,z.maximum.1]
  linarith

theorem Fit.single (p : Fit w q ρ s m r h A U D C K) (a : Upper M (slack w)) :
    Upper (oneCost eps (capX w) U (2*(r:ℝ)^2) D C (topT r h A) K (energyCap K M r h))
      (offLog w q ρ s m + 17*slack w) := by
  have z := p.domain
  have e := (p.ends a).widen (y := offLog w q ρ s m + 16*slack w) (by
    unfold slack; linarith only [z.pos])
  have o := ((z.two.mul p.pcount).mul (p.ordinary a)).widen
    (y := offLog w q ρ s m + 16*slack w) (by linarith)
  exact (e.plus o z.two.le).widen (by linarith)

theorem Fit.zeroCost (p : Fit w q ρ s m r h A U D C K) (a : Upper M (slack w)) :
    Upper (diagonalCost r h K M D C) (diagLog w q ρ s m + 8*slack w) := by
  have c := p.domain.small (by norm_num : (0:ℝ) ≤ 42) (by norm_num)
  apply ((((((c.mul p.chi).mul p.dhi).mul (a.pow 2)).mul p.rhi).mul p.hhi).mul p.small).widen
  push_cast
  unfold diagLog
  linarith

theorem Fit.budget (p : Fit w q ρ s m r h A U D C K) (a : Upper M (slack w)) :
    Upper (Smooth.budget r h A K M eps (capX w) U D C K)
      (max (diagLog w q ρ s m) (offLog w q ρ s m) + 20*slack w) := by
  have z := p.domain
  have c := z.small (by norm_num : (0:ℝ) ≤ 4) (by norm_num)
  have sum := (c.mul p.tcount).mul (p.single a)
  have dl := le_max_left (diagLog w q ρ s m) (offLog w q ρ s m)
  have ol := le_max_right (diagLog w q ρ s m) (offLog w q ρ s m)
  let t := max (diagLog w q ρ s m) (offLog w q ρ s m) + 19*slack w
  have l := (p.zeroCost a).widen (y := t) (by unfold t slack; linarith only [dl,z.pos])
  have v := sum.widen (y := t) (by unfold t; linarith only [ol])
  exact (l.plus v z.two.le).widen (by unfold t; linarith)

/-- N includes the Poisson factor M_orig/(QRS). M is the row bound.
The losses from Q are all present in the first, third and fourth factors. -/
theorem Fit.paid (p : Fit w q ρ s m r h A U D C K)
    (a : Upper M (slack w)) (z : Upper N (slack w - freqLog q ρ s m))
    (d₀ : Upper (d:ℝ) (q+slack w)) (f₀ : Upper (f:ℝ) (slack w)) :
    Upper ((d:ℝ)^2 * (42*C*D) * ((f:ℝ)*(2*d)) * N^2 *
      Smooth.budget r h A K M eps (capX w) U D C K) (1.998*w) := by
  have t := p.domain
  have c := t.small (by norm_num : (0:ℝ) ≤ 42) (by norm_num)
  have l := (d₀.pow 2).mul ((c.mul p.chi).mul p.dhi)
  have v := (l.mul (f₀.mul (t.two.mul d₀))).mul (z.pow 2)
  apply (v.mul (p.budget a)).widen
  push_cast
  rcases le_total (diagLog w q ρ s m) (offLog w q ρ s m) with hi | hi
  · rw [max_eq_right hi]
    unfold offLog freqLog slack
    linarith only [t.pos,t.maximum.2]
  rw [max_eq_left hi]
  unfold diagLog freqLog slack
  linarith only [t.pos,t.qhi,t.shi,t.mlo]

#print axioms Fit.ordinary
#print axioms Fit.ends
#print axioms Fit.zeroCost
#print axioms Fit.budget
#print axioms Fit.paid
end Gap287.G41.Smooth
end
