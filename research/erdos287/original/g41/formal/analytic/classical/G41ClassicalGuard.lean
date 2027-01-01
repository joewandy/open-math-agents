import G41ClassicalPowers
import G41ClassicalCover

/-! The numerical hypotheses on a separated Type I block. All lengths
are the actual lengths. Upper bounds permit multiplicative rounding by
exp(w/10^6), with w the logarithm of the argument. -/
noncomputable section
namespace Gap287.G41.Smooth
open Real Finset Erdos287 Erdos287.PairPrimeMoment Gap287.Signed
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

abbrev eps : ℝ := (1/10^15)/3
abbrev capX (w : ℝ) := Real.exp (3*w)

structure Scales (w q ρ s m : ℝ) (r h : ℕ) (A : ℤ) (U D C : ℝ) : Prop where
  domain : Domain w q ρ s m
  nonzero : A ≠ 0
  amplitude : Upper (A.natAbs:ℝ) (slack w)
  rpos : 0 < r
  rlo : exp (ρ-slack w) ≤ (r:ℝ)
  rhi : Upper (r:ℝ) (ρ+slack w)
  hhi : Upper (h:ℝ) (freqLog q ρ s m + slack w)
  unit : 1 < U
  ulo : exp (q-slack w) ≤ U
  uhi : Upper U (q+slack w)
  freeD : 1 ≤ D
  dlo : exp (w-m-slack w) ≤ D
  dhi : Upper D (w-m+slack w)
  freeC : 1 ≤ C
  clo : exp (s-slack w) ≤ C
  chi : Upper C (s+slack w)

structure Fit (w q ρ s m : ℝ) (r h : ℕ) (A : ℤ) (U D C K : ℝ) : Prop
    extends Scales w q ρ s m r h A U D C where
  div1 : 1 ≤ K
  small : Upper K (slack w)
  divs : ∀ n : ℕ, (n:ℝ) ≤ capX w → (n.divisors.card:ℝ) ≤ K

variable {w q ρ s m U D C K : ℝ} {r h : ℕ} {A : ℤ} {R H : Finset ℕ}

theorem Domain.two (z : Domain w q ρ s m) : Upper 2 (slack w) :=
  z.small (by norm_num) (by norm_num)

theorem Domain.trunc (z : Domain w q ρ s m) : Upper ((capX w)^eps) (slack w) := by
  unfold capX
  rw [← exp_mul]
  exact ⟨(exp_pos _).le,exp_le_exp.mpr (by unfold eps slack; linarith only [z.pos])⟩

theorem Fit.box (p : Fit w q ρ s m r h A U D C K) (rows : R ⊆ Ico r (2*r))
    (freq : H ⊆ Ioc 0 h) : Box R H A r h K := by
  have z := p.domain
  have sh : h ≤ r := by
    have t := p.hhi.le.trans (le_trans (b := exp (ρ-slack w))
      (exp_le_exp.mpr (by unfold freqLog slack; linarith only [z.pos,z.shi,z.qhi,z.mlo])) p.rlo)
    exact_mod_cast t
  have rr (i : ℕ) (hi : i ∈ R) : Upper (i:ℝ) w := by
    have a : (i:ℝ) ≤ 2 * (r:ℝ) := by exact_mod_cast (mem_Ico.mp (rows hi)).2.le
    exact ⟨Nat.cast_nonneg _,a.trans (((z.two.mul p.rhi).widen
      (by unfold slack; linarith only [z.pos,z.rhi] : slack w + (ρ+slack w) ≤ w)).le)⟩
  refine ⟨p.nonzero,p.rpos,sh,rows,freq,p.div1,?_,?_,?_⟩
  · intro i hi
    exact p.divs i ((rr i hi).widen (by linarith only [z.pos] : w ≤ 3*w)).le
  · intro i hi j hj
    apply p.divs
    rw [Nat.cast_mul]
    exact (((rr i hi).mul (rr j hj)).widen (by linarith only [z.pos] : w+w ≤ 3*w)).le
  intro i hi j hj
  have a : (j:ℝ) ≤ r := by exact_mod_cast ((mem_Ioc.mp (freq hj)).2.trans sh)
  apply p.divs
  rw [Nat.cast_mul]
  apply (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg i)).trans
  exact (((rr i hi).mul p.rhi).widen (by unfold slack; linarith only [z.pos,z.rhi] :
    w+(ρ+slack w) ≤ 3*w)).le

theorem Fit.vcap (p : Fit w q ρ s m r h A U D C K) :
    Upper (2*(r:ℝ)^2) (2*ρ + 3*slack w) := by
  apply (p.domain.two.mul (p.rhi.pow 2)).widen
  push_cast
  linarith

theorem Fit.tcap (p : Fit w q ρ s m r h A U D C K) :
    Upper (topT r h A:ℝ) (ρ + freqLog q ρ s m + 4*slack w) := by
  have z := p.domain
  have a := z.small (by norm_num : (0:ℝ) ≤ 4) (by norm_num)
  simp only [topT,Nat.cast_max,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
  apply Upper.maxOne
  · apply (((a.mul p.amplitude).mul p.rhi).mul p.hhi).widen
    linarith
  unfold freqLog slack
  linarith only [z.pos,z.mhi,z.shi,z.lower,z.qhi]

theorem Fit.pcap (p : Fit w q ρ s m r h A U D C K) :
    Upper (peak r eps (capX w) D C) (2*ρ+s+m-w + 7*slack w) := by
  have z := p.domain
  have l := z.small (by norm_num : (0:ℝ) ≤ 30) (by norm_num)
  have t := (p.vcap.mul p.chi).div p.dlo
  have n : 0 ≤ 2*ρ + 3*slack w + (s+slack w) - (w-m-slack w) := by
    unfold slack
    linarith only [z.pos,z.lower,z.qhi,z.shi,z.mlo]
  exact ((l.mul z.trunc).mul (t.maxOne n)).widen (by linarith)

theorem Fit.level (p : Fit w q ρ s m r h A U D C K) :
    exp (q + 2*ρ - 3*slack w) ≤ U * (r:ℝ)^2 := by
  rw [show q + 2*ρ - 3*slack w = (q-slack w) + (2:ℕ) * (ρ-slack w) by push_cast; ring,
    exp_add,exp_nat_mul]
  exact mul_le_mul p.ulo (pow_le_pow_left₀ (exp_pos _).le p.rlo _) (by positivity) p.uhi.nn

theorem Fit.height (p : Fit w q ρ s m r h A U D C K) :
    100 * Real.exp 6 ≤ Gap287.Signed.height U ((r:ℝ)^2) C
      (peak r eps (capX w) D C) (topT r h A) := by
  have z := p.domain
  have top : 0 < topT r h A := zero_lt_one.trans_le (le_max_left _ _)
  have peakPos : 0 < peak r eps (capX w) D C := by unfold peak capX; positivity
  have k : Upper (100 * (2 * Real.pi)) (slack w) :=
    z.small (by positivity) (by linarith only [Real.pi_lt_four])
  have e : Upper (exp 6) (slack w) :=
    ⟨(exp_pos _).le, exp_le_exp.mpr (by unfold slack; linarith only [z.huge])⟩
  have c := (k.mul e).mul (p.pcap.mul p.tcap).sqrt
  have low : exp (2*(ρ-slack w) + (s-slack w) + (q-slack w)/2) ≤
      (r:ℝ)^2 * C * Real.sqrt U := by
    have a := pow_le_pow_left₀ (exp_pos _).le p.rlo 2
    rw [← exp_nat_mul] at a
    push_cast at a
    have b : exp ((q-slack w)/2) ≤ Real.sqrt U := by
      rw [div_eq_mul_one_div,exp_mul,← sqrt_eq_rpow]
      exact Real.sqrt_le_sqrt p.ulo
    rw [exp_add,exp_add]
    exact mul_le_mul (mul_le_mul a p.clo (exp_pos _).le (sq_nonneg _)) b
      (exp_pos _).le (mul_nonneg (sq_nonneg _) p.chi.nn)
  rw [Gap287.Signed.height,le_div_iff₀ (by positivity)]
  apply le_trans _ low
  apply le_trans _ (c.widen (y := 2*(ρ-slack w) + (s-slack w) + (q-slack w)/2)
    (by unfold freqLog slack; linarith only [z.pos])).le
  exact le_of_eq (by ring)

theorem Fit.guard (p : Fit w q ρ s m r h A U D C K) :
    Guard r h A eps (capX w) U D C K := by
  have z := p.domain
  have r1 : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r from p.rpos)
  have t : (1:ℝ) ≤ topT r h A := by exact_mod_cast (le_max_left 1 (4 * A.natAbs * r * h))
  refine ⟨⟨by norm_num [eps],by norm_num [eps],one_le_exp_iff.mpr (by linarith only [z.pos]),
    p.unit,one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ r1),p.freeD,p.freeC,t,
    ?_,?_,?_,?_,?_⟩,p.div1,?_,?_,?_,p.height⟩
  · exact (p.uhi.widen (by unfold slack; linarith only [z.pos,z.qhi] : q+slack w ≤ 3*w)).le
  · exact (p.vcap.widen (by unfold slack; linarith only [z.pos,z.rhi] :
      2*ρ + 3*slack w ≤ 3*w)).le
  · exact (p.dhi.widen (by unfold slack; linarith only [z.pos,z.mlo] :
      w-m+slack w ≤ 3*w)).le
  · exact (p.chi.widen (by unfold slack; linarith only [z.pos,z.shi] : s+slack w ≤ 3*w)).le
  · refine (p.tcap.widen (y := 3*w) ?_).le
    unfold freqLog slack
    linarith only [z.pos,z.shi,z.rhi,z.qhi,z.mlo]
  · intro l _ hi
    apply p.divs
    apply hi.trans
    have v := z.small (by norm_num : (0:ℝ) ≤ 8) (by norm_num)
    refine ((v.mul (p.uhi.mul (p.rhi.pow 2))).widen (y := 3*w) ?_).le
    push_cast
    unfold slack
    linarith only [z.pos,z.qhi,z.rhi]
  · refine p.pcap.le.trans (le_trans ?_ p.level)
    apply exp_le_exp.mpr
    unfold slack
    linarith only [z.pos,z.upper,z.shi,z.mhi]
  refine p.tcap.le.trans (le_trans ?_ p.level)
  apply exp_le_exp.mpr
  unfold freqLog slack
  linarith only [z.pos,z.shi,z.mlo]

#print axioms Fit.box
#print axioms Fit.vcap
#print axioms Fit.tcap
#print axioms Fit.pcap
#print axioms Fit.height
#print axioms Fit.guard
end Gap287.G41.Smooth
end
