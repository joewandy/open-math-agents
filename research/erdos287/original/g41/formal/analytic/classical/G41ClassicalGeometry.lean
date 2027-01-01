import G41ClassicalFrame

/-! Window geometry before assigning concrete HB endpoints.
The smooth exponent is raised to 0.465 only when needed. -/
noncomputable section
namespace Gap287.G41.Smooth
open Real Finset
open scoped Classical
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false

def thin (w : ℝ) := exp (w-w^(0.04:ℝ))
def smoothLog (w : ℝ) (M : ℕ) := max (0.465*w) (log M)

variable {w m : ℝ} {M N D Y : ℕ} {V : Finset ℕ} {a : ℕ → ℝ}

theorem Room.thin_gt (z : Room w) : 1 < thin w := by
  rw [thin,one_lt_exp_iff]
  have e := z.sublinear (by norm_num : (0.04:ℝ) ≤ 0.1)
  unfold tiny at e
  linarith only [z.pos,e]

theorem Room.quarter (z : Room w) : exp (w-13*margin w) ≤ thin w / 4 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
  have c : Upper 4 (margin w) := z.const (by norm_num) (by linarith only [z.pos])
  have e := z.sublinear (by norm_num : (0.04:ℝ) ≤ 0.1)
  unfold tiny at e
  unfold thin
  apply ((exp_upper _).mul c).le.trans
  apply exp_le_exp.mpr
  unfold margin
  linarith only [z.pos,e]

theorem Room.edge_hi (z : Room w) (pm : 0 < M) (h : Y < 2*M) :
    Upper (Y:ℝ) (smoothLog w M+margin w) := by
  have c : Upper 2 (margin w) := ⟨by norm_num,z.two⟩
  have d := (cast_upper pm).widen (show log M ≤ smoothLog w M from le_max_right _ _)
  refine ⟨Nat.cast_nonneg _,le_trans ?_ (d.mul c).le⟩
  rw [mul_comm]
  exact_mod_cast h.le

theorem Room.geometry (z : Room w) (pm : 0 < M) (pn : 0 < N) (lo : N ≤ D) (hi : D ≤ 64*N)
    (lb : thin w < (M:ℝ)*N) (ub : (M:ℝ)*N ≤ exp w) (short : (N:ℝ) ≤ exp (0.535*w)) :
    Frame w (smoothLog w M) D := by
  have mp : (0:ℝ) < M := Nat.cast_pos.mpr pm
  have np : (0:ℝ) < N := Nat.cast_pos.mpr pn
  have high := (log_le_log (mul_pos mp np) ub).trans_eq (log_exp _)
  have low := log_le_log (show 0 < thin w from exp_pos _) lb.le
  rw [log_mul mp.ne' np.ne'] at high
  rw [thin,log_exp,log_mul mp.ne' np.ne'] at low
  have b : log N ≤ 0.535*w := (log_le_log np short).trans_eq (log_exp _)
  have n₀ : 0 ≤ log N := log_nonneg (by exact_mod_cast pn)
  have sm : w^(0.04:ℝ) ≤ margin w := by
    apply (z.sublinear (by norm_num : (0.04:ℝ) ≤ 0.1)).trans
    unfold tiny margin
    linarith only [z.pos]
  have p₀ : log M ≤ smoothLog w M := le_max_right _ _
  refine ⟨z,le_max_left _ _,max_le (by linarith only [z.pos])
    (by linarith only [high,n₀]),pn.trans_le lo,?_,?_⟩
  · apply le_trans _ (Nat.cast_le.mpr lo : (N:ℝ) ≤ D)
    apply le_trans _ (exp_log np).le
    exact exp_le_exp.mpr (by linarith only [low,sm,p₀])
  have ns : log N ≤ w-smoothLog w M := by
    rw [le_sub_comm,smoothLog]
    exact max_le (by linarith only [b]) (by linarith only [high])
  have c : Upper 64 (margin w) := z.const (by norm_num) (by linarith only [z.pos])
  apply le_trans _ (((cast_upper pn).widen ns).mul c).le
  rw [mul_comm]
  exact_mod_cast hi

theorem Frame.short_coefficient (z : Frame w m D) {v : ℕ} (hv : v ∈ Icc D (4*D))
    {a : ℝ} (ha : |a| ≤ (2+w)^8*(v.divisors.card:ℝ)^8) : ‖(a:ℂ)‖ ≤ loss w := by
  rw [Complex.norm_real,Real.norm_eq_abs]
  apply ha.trans
  have l : Upper (2+w) (tiny w) :=
    ⟨by linarith only [z.pos],le_trans (by linarith only [z.pos]) z.toRoom.small⟩
  have cap : (v:ℝ) ≤ exp (3*w) := by
    have c : Upper 4 (margin w) := z.toRoom.const (by norm_num) (by linarith only [z.pos])
    have d : Upper (D:ℝ) (w-m+margin w) := ⟨Nat.cast_nonneg _,z.high⟩
    apply le_trans (by exact_mod_cast (mem_Icc.mp hv).2 : (v:ℝ) ≤ 4*D)
    apply (c.mul d).le.trans
    apply exp_le_exp.mpr
    unfold margin
    linarith only [z.pos,z.long]
  have t : Upper (v.divisors.card:ℝ) (w/10^55) :=
    ⟨Nat.cast_nonneg _,z.toRoom.divisor v cap⟩
  change _ ≤ exp (margin w)
  apply ((l.pow 8).mul (t.pow 8)).le.trans
  apply exp_le_exp.mpr
  push_cast
  unfold tiny margin
  linarith only [z.pos]

theorem Frame.strip (z : Frame w m D) (sub : V ⊆ Icc D (4*D))
    (ha : ∀ v, |a v| ≤ (2+w)^8*(v.divisors.card:ℝ)^8) :
    Strip w m D V (fun v => (a v:ℂ)) :=
  ⟨z,sub,fun v hv => z.short_coefficient (sub hv) (ha v)⟩

#print axioms Room.geometry
#print axioms Frame.strip
end Gap287.G41.Smooth
end
