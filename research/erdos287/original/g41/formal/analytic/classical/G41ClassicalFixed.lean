import G41ClassicalGuard

/-! Pay the actual spectral constant, derivative budget, logarithms,
frequency counts, and the signed block energy at logarithmic scale w. -/
noncomputable section
namespace Gap287.G41.Smooth
open Real Finset Erdos287 Erdos287.PairPrimeMoment Erdos287.ClassicalDI.CorrectedBound
open Gap287.Signed
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
attribute [local irreducible] DICutoff.order

variable {w q ρ s m U D C K M V T : ℝ} {r h : ℕ} {A : ℤ}

theorem Domain.spectralExponent (z : Domain w q ρ s m) (n : ℕ) (hn : (n:ℝ) ≤ 10^57) :
    Upper ((2 : ℝ) ^ ((2 : ℝ) ^ n)) (slack w) := by
  have wp := zero_lt_one.trans_le z.pos
  have two := Real.log_le_self (by norm_num : (0:ℝ) ≤ 2)
  have t : (2:ℝ)^n * (2 * 10^6) ≤ w := by
    rw [← log_le_log_iff (by positivity) wp, log_mul (by positivity) (by positivity),log_pow]
    linarith only [mul_le_mul_of_nonneg_left two (Nat.cast_nonneg n), hn, z.large,
      Real.log_le_self (by norm_num : (0:ℝ) ≤ 2*10^6)]
  refine ⟨by positivity,?_⟩
  rw [← log_le_log_iff (by positivity) (exp_pos _),log_rpow (by norm_num),log_exp]
  unfold slack
  linarith only [t, mul_le_mul_of_nonneg_left two (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) n)]

theorem Domain.derivatives (z : Domain w q ρ s m) (n : ℕ) (hn : (n:ℝ) ≤ 10^20) :
    Upper ((16 * ((n:ℝ)+1))^n) (slack w) := by
  have nn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  refine ⟨by positivity,?_⟩
  rw [← log_le_log_iff (by positivity) (exp_pos _),log_pow,log_exp]
  have t := mul_le_mul_of_nonneg_left (log_le_self
    (by positivity : 0 ≤ 16*((n:ℝ)+1))) nn
  unfold slack
  nlinarith only [t,hn,z.huge,mul_le_mul_of_nonneg_left hn nn]

theorem Domain.tail (z : Domain w q ρ s m) :
    Upper ((capX w) ^ (6 - eps * (DICutoff.order : ℝ))) 0 := by
  rw [capX,← exp_mul]
  refine ⟨(exp_pos _).le,exp_le_exp.mpr ?_⟩
  apply mul_nonpos_of_nonneg_of_nonpos (by linarith only [z.pos])
  norm_num [eps,DICutoff.order]

theorem Domain.count (z : Domain w q ρ s m) (n : ℕ) (hn : Upper (n:ℝ) (20*w)) :
    Upper ((Nat.log 2 n:ℝ)+1) (slack w) := by
  by_cases h : n = 0
  · subst n
    simpa using z.small (by norm_num : (0:ℝ) ≤ 1) (by norm_num)
  have a : (2:ℝ)^Nat.log 2 n ≤ (n:ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 h
  have b := log_le_log (by positivity) (a.trans hn.le)
  rw [log_pow,log_exp] at b
  have l : (1:ℝ)/2 ≤ log 2 := by linarith only [log_two_gt_d9]
  have v := mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α := ℝ) (Nat.log 2 n))
  exact ⟨by positivity, (show (Nat.log 2 n:ℝ)+1 ≤ 1000000+1000*w by
    linarith only [z.pos,b,v]).trans z.logRoom⟩

theorem Fit.tcount (p : Fit w q ρ s m r h A U D C K) :
    Upper ((Nat.log 2 (topT r h A):ℝ)+1) (slack w) :=
  p.domain.count _ ⟨Nat.cast_nonneg _, p.guard.base.tx.trans
    (exp_le_exp.mpr (by linarith only [p.domain.pos]))⟩

theorem Fit.pcount (p : Fit w q ρ s m r h A U D C K) :
    Upper ((indices eps (capX w) (2*(r:ℝ)^2) C D).card:ℝ) (slack w) := by
  let y := completionHeight eps (capX w) (2*(r:ℝ)^2) C D
  have yp := completionHeight_ge_two (V := 2*(r:ℝ)^2) (C := C) (D := D)
    p.guard.base.cap p.guard.base.eps
  have y0 : 0 ≤ y := (by norm_num : (0:ℝ) ≤ 2).trans yp
  have le : y ≤ peak r eps (capX w) D C :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by norm_num : (10:ℝ) ≤ 30) p.domain.trunc.nn) (zero_le_one.trans (le_max_left _ _))
  have z := p.domain
  have big : y ≤ exp (20*w) :=
    le.trans (p.pcap.widen (by unfold slack; linarith only [z.pos,z.upper,z.qhi,z.mhi,z.rhi] :
      2*ρ+s+m-w + 7*slack w ≤ 20*w)).le
  simp only [indices,card_range,secondHRoundIndex,Nat.cast_add,Nat.cast_one]
  exact z.count ⌊y⌋₊ ⟨Nat.cast_nonneg _, (Nat.floor_le y0).trans big⟩

theorem Fit.energy (p : Fit w q ρ s m r h A U D C K) (a : Upper M (slack w)) :
    Upper (energyCap K M r h) (2*ρ+2*freqLog q ρ s m + 11*slack w) := by
  have l := p.domain.small (by norm_num : (0:ℝ) ≤ 3) (by norm_num)
  apply ((((l.mul (a.pow 4)).mul (p.small.pow 2)).mul (p.rhi.pow 2)).mul (p.hhi.pow 2)).widen
  push_cast
  linarith

theorem Domain.logV (z : Domain w q ρ s m) (v : 1 ≤ V) (vh : V ≤ capX w) :
    Upper (1+log (4*V)) (slack w) := by
  apply z.log_factor (by linarith only [v])
  apply ((z.small (by norm_num : (0:ℝ) ≤ 4) (by norm_num)).mul
    (show Upper V (3*w) from ⟨zero_le_one.trans v,vh⟩)).widen
  unfold slack
  linarith only [z.pos]

theorem Domain.logT (z : Domain w q ρ s m) (t : 1 ≤ T) (th : T ≤ capX w) :
    Upper (1+log (2*T)) (slack w) := by
  apply z.log_factor (by linarith only [t])
  apply (z.two.mul (show Upper T (3*w) from ⟨zero_le_one.trans t,th⟩)).widen
  unfold slack
  linarith only [z.pos]

theorem Domain.logY (z : Domain w q ρ s m) (g : Ranges eps (capX w) U V D C T) :
    Upper (1+log (2*(V*C*Real.sqrt U))) (slack w) := by
  apply z.log_factor
  · exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le g.v g.c) (Real.one_le_sqrt.mpr g.u.le))
  have v : Upper V (3*w) := ⟨zero_le_one.trans g.v, g.vx⟩
  have c : Upper C (3*w) := ⟨zero_le_one.trans g.c, g.cx⟩
  have u : Upper U (3*w) := ⟨zero_le_one.trans g.u.le, g.ux⟩
  apply (z.two.mul ((v.mul c).mul u.sqrt)).widen
  unfold slack
  linarith only [z.pos]

theorem Domain.levelFactor (z : Domain w q ρ s m) (g : Ranges eps (capX w) U V D C T) :
    Upper ((U*V)^(5 * ((1:ℝ)/10^15))) (slack w) := by
  have v : Upper V (3*w) := ⟨zero_le_one.trans g.v, g.vx⟩
  have u : Upper U (3*w) := ⟨zero_le_one.trans g.u.le, g.ux⟩
  apply ((u.mul v).rpow (by norm_num : (0:ℝ) ≤ 5 * ((1:ℝ)/10^15))).widen
  unfold slack
  linarith only [z.pos]

#print axioms Domain.spectralExponent
#print axioms Domain.derivatives
#print axioms Domain.tail
#print axioms Fit.tcount
#print axioms Fit.pcount
#print axioms Fit.energy
end Gap287.G41.Smooth
end
