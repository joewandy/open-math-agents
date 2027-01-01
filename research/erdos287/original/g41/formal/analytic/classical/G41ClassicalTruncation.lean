import G41ClassicalPoisson
import G41ClassicalFrame
import Erdos287.SinglePrimeMoment.TotientSeries

/-! Pointwise first truncation and moving unit-average costs. An
arbitrarily short frequency range, including an empty one, is allowed. -/
noncomputable section
namespace Gap287.G41.Smooth
open Real Finset
open scoped Classical
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false

def degree : ℕ := 10^8
theorem degree_real : (degree:ℝ) = 10^8 := by norm_num [degree]
theorem degree_two : 2 ≤ degree := by norm_num [degree]
def rate (w m : ℝ) := 8*((degree:ℝ)+1)/width w m

variable {ι : Type} {P : Block ι} {w m x a : ℝ} {D Y n : ℕ}

theorem inverse_upper (h : exp x ≤ a) : Upper a⁻¹ (-x) := by
  have p := (exp_pos _).trans_le h
  refine ⟨(inv_pos.mpr p).le,?_⟩
  rw [exp_neg]
  exact inv_anti₀ (exp_pos _) h

theorem rate_nonneg (w m : ℝ) : 0 ≤ rate w m := by
  unfold rate width
  positivity

theorem Room.rate (z : Room w) (m : ℝ) : Upper (rate w m) (21*margin w-m) := by
  have g : Upper (8*((degree:ℝ)+1)) (margin w) := by
    rw [degree_real]
    exact z.const (by norm_num) (by linarith only [z.pos])
  exact (g.div (le_refl (width w m))).widen (by linarith)

theorem Block.Valid.tail_estimate (u : P.Valid w) (z : Frame w m D)
    (ey : Upper (Y:ℝ) (m+margin w)) (up : Upper (n:ℝ) (P.axis+margin w)) :
    Upper (costTail Y (rate w m) (P.band w m) degree (P.f*n)) (-m+105*margin w) := by
  have f : Upper (P.f:ℝ) (margin w) := ⟨Nat.cast_nonneg _,u.smallF⟩
  have g : Upper 8 (margin w) :=
    z.toRoom.const (by norm_num) (by linarith only [z.pos])
  have r : Upper (((P.f*n:ℕ):ℝ)/P.band w m)
      (margin w+(P.axis+margin w)-(P.axis-m+50*margin w)) := by
    rw [Nat.cast_mul]
    exact (f.mul up).div le_rfl
  have d := ((z.toRoom.rate m).mul r).pow degree
  have b : Upper (P.band w m) (P.axis-m+50*margin w) := exp_upper _
  rw [costTail]
  apply (((g.mul ey).mul d).mul (b.pow 2)).widen
  rw [degree_real]
  push_cast
  unfold margin
  linarith only [z.pos,z.top,u.axis_top]

theorem Block.Valid.mean_estimate (u : P.Valid w) (z : Frame w m D)
    (ey : Upper (Y:ℝ) (m+margin w)) (lo : exp P.axis ≤ n)
    (up : Upper (n:ℝ) (P.axis+margin w)) :
    Upper (costMean Y (P.band w m) P.f n) (-m+105*margin w) := by
  have div : Upper (n.divisors.card:ℝ) (margin w) := by
    have e : (n:ℝ) ≤ exp (3*w) := by
      apply up.le.trans
      apply exp_le_exp.mpr
      unfold margin
      linarith only [z.pos,u.axis_top]
    have d : Upper (n.divisors.card:ℝ) (w/10^55) :=
      ⟨Nat.cast_nonneg _,z.toRoom.divisor n e⟩
    apply d.widen
    unfold margin
    linarith only [z.pos]
  have den : exp (P.axis-margin w) ≤ (n.totient:ℝ) := by
    rw [exp_sub,div_le_iff₀ (exp_pos _)]
    have e : (n:ℝ) ≤ (n.totient:ℝ)*n.divisors.card := by
      exact_mod_cast Erdos287.SinglePrimeMoment.le_totient_mul_divisor_card n
    exact lo.trans (e.trans (mul_le_mul_of_nonneg_left div.le (Nat.cast_nonneg _)))
  have fn : exp P.axis ≤ ((P.f*n:ℕ):ℝ) := by
    apply lo.trans
    exact_mod_cast Nat.le_mul_of_pos_left n u.fp
  have g : Upper 2 (margin w) := ⟨by norm_num,z.toRoom.two⟩
  have b : Upper (P.band w m) (P.axis-m+50*margin w) := exp_upper _
  rw [costMean]
  apply ((g.mul b).mul (((inverse_upper fn).mul ey).mul ((div.mul b).div den))).widen
  unfold margin
  linarith only [z.pos]

theorem Block.Valid.poisson_cost (u : P.Valid w) (z : Frame w m D)
    (ey : Upper (Y:ℝ) (m+margin w)) (lo : exp P.axis ≤ n)
    (up : Upper (n:ℝ) (P.axis+margin w)) :
    costTail Y (rate w m) (P.band w m) degree (P.f*n) + costMean Y (P.band w m) P.f n ≤
      exp (-m+106*margin w) :=
  (((u.tail_estimate z ey up).plus (u.mean_estimate z ey lo up) z.toRoom.two).widen
    (by linarith)).le

#print axioms Block.Valid.tail_estimate
#print axioms Block.Valid.mean_estimate
#print axioms Block.Valid.poisson_cost
end Gap287.G41.Smooth
end
