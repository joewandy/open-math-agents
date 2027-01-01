import G41ClassicalPartial
import G41ClassicalGeometry
import G41HBQuarter

/-! Type I on the actual four HB strips, including the full sharp
window, the HB coefficient and the real logarithmic long factor. -/
noncomputable section
namespace Gap287.G41.Smooth
open Finset Real HB
open scoped Classical
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

variable {x : ℝ} {k : ℕ} {K : ℕ → ℝ}

theorem room_height (bk : 10^60 ≤ k) (h : Marked.Height k (log x)) : Room (log x) := by
  have e : (10:ℝ)^60 ≤ k := by exact_mod_cast bk
  exact ⟨h.vp,by nlinarith only [e,h.guard,
    mul_le_mul_of_nonneg_right e (Nat.cast_nonneg (α := ℝ) k)]⟩

theorem capped_of_pointwise (z : Room (log x))
    (b : ∀ n : ℕ, 256*Thin.Y x < n → (n:ℝ) < x → |K n| ≤ exp ((log x)^(0.038:ℝ))) :
    Capped x (256*Thin.Y x) K := by
  intro n lo hi
  apply (b n lo hi).trans
  apply exp_le_exp.mpr
  apply (z.sublinear (by norm_num : (0.038:ℝ) ≤ 0.1)).trans
  unfold tiny
  linarith only [z.pos]

theorem Packed.four (h : Packed x (256*Thin.Y x) K) (z : Room (log x)) (xp : 0 < x)
    (c : Capped x (256*Thin.Y x) K) : Windows.Four x K := by
  intro j hj hj4 b hb hi f hf t _ht i hi4
  have thin_eq : thin (log x) = Thin.Y x := by
    rw [thin,exp_sub,exp_log xp,Thin.Y]
  have y1 : 1 < Thin.Y x := z.thin_gt.trans_eq thin_eq
  have yp := zero_lt_one.trans y1
  have x1 : 1 ≤ x := (one_le_exp_iff.mpr (zero_le_one.trans z.pos)).trans_eq (exp_log xp)
  obtain ⟨lb,ub,ml,nu⟩ := WindowI.scales x1 y1.le hj hj4 hb hi
  have mp := WindowI.positiveM x j b
  have np := WindowI.positiveN x j b
  have d := Windows.base_bounds (WindowI.N x j b) hi4
  have frame := z.geometry mp np d.1 d.2 (thin_eq.trans_lt lb)
    (ub.trans_eq (exp_log xp).symm) (by
      rw [Real.rpow_def_of_pos xp,mul_comm] at nu
      exact nu)
  let V := Windows.strip (Windows.testSet x j b t) (WindowI.N x j b) i
  have strip : Strip (log x) (smoothLog (log x) (WindowI.M x j b))
      (Windows.base (WindowI.N x j b) i) V (fun n => (WindowI.coeff x j b n:ℂ)) :=
    frame.strip (Windows.strip_range _ _ _) (WindowI.pointwise x1 hj hj4 hb)
  obtain ⟨lo,up,_⟩ := WindowI.ranges hj hj4 hi (Thin.Y x) (Thin.delta x) t
  have ml0 : (1:ℝ) < WindowI.M x j b :=
    (Real.one_lt_rpow y1 (by norm_num : (0:ℝ) < 0.465)).trans_le ml
  have ml1 : 1 < WindowI.M x j b := by exact_mod_cast ml0
  let L := WindowI.loU x j b (Thin.delta x) t - 1
  let Y := WindowI.hiU x j b t
  have lp : 1 ≤ L := by unfold L; omega
  have iv : Icc (WindowI.loU x j b (Thin.delta x) t) Y = Ioc L Y := by
    ext u
    rw [mem_Icc,mem_Ioc]
    unfold L
    omega
  have bnd : Legal x (256*Thin.Y x) V L Y := by
    intro u hu v hv
    rw [← iv] at hu
    have e := WindowI.inside xp yp hu (mem_inter.mp hv).1
    rw [Nat.cast_mul]
    exact e
  rw [show Icc (WindowI.loU x j b (Thin.delta x) t) (WindowI.hiU x j b t) = Ioc L Y from iv]
  exact (h.rectangle c strip bnd lp (z.edge_hi mp up) hf).trans
    (z.quarter.trans_eq (by rw [thin_eq]))

theorem Packed.windows (h : Packed x (256*Thin.Y x) K) (xp : 0 < x)
    (bk : 10^60 ≤ k) (height : Marked.Height k (log x))
    (b : ∀ n : ℕ, 256*Thin.Y x < n → (n:ℝ) < x → |K n| ≤ exp ((log x)^(0.038:ℝ))) :
    Windows.Smooth x K := by
  have z := room_height bk height
  exact (h.four z xp (capped_of_pointwise z b)).smooth

#print axioms room_height
#print axioms Packed.four
#print axioms Packed.windows
end Gap287.G41.Smooth
end
