import G41RosserLaw
import G41RosserEnvelope

/-! Monotonicity for every parameter and an exponential bound on the gap.
The two price curves are in units with s U(s) = 2 before the first delay. -/
noncomputable section
namespace Gap287.G41.Rosser
open Real Set Price MeasureTheory Filter
open scoped Topology
set_option maxHeartbeats 2500000

variable {C : Curves} {x y t c : ℝ}

theorem GlobalLaw.shift (e : GlobalLaw C) (p : Bool) (lo : 2 ≤ x) (le : x ≤ y) :
    y*C.f p y - x*C.f p x = -(∫ z in x-1..y-1, C.f (!p) z) := by
  cases p
  · change y*(-C.L y) - x*(-C.L x) = -(∫ z in x-1..y-1, C.U z)
    linarith only [e.lower _ _ lo le]
  change y*C.U y - x*C.U x = -(∫ z in x-1..y-1, -C.L z)
  rw [intervalIntegral.integral_neg,neg_neg,e.upper _ _ lo le]

private lemma stepLe (e : GlobalLaw C) (p : Bool) (lo : 2 ≤ x) (le : x ≤ y)
    (b : ∀ z ∈ Icc (x-1) (y-1), -C.f p x ≤ C.f (!p) z) :
    C.f p y ≤ C.f p x := by
  have cmp : (∫ _ in x-1..y-1, -C.f p x) ≤ ∫ z in x-1..y-1, C.f (!p) z :=
    intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      ((curveCont e.chart _).intervalIntegrable _ _) b
  rw [intervalIntegral.integral_const,smul_eq_mul] at cmp
  apply le_of_mul_le_mul_left _ (show 0 < y by linarith)
  linarith only [cmp,e.shift p lo le]

private def Anti (C : Curves) (t : ℝ) :=
  ∀ (p : Bool) (x y : ℝ), 1 ≤ x → x ≤ y → y ≤ t → C.f p y ≤ C.f p x

private lemma rise (e : GlobalLaw C) (lo : 2 ≤ t) (h : Anti C t) : Anti C (t+1) := by
  have gap (p : Bool) (y : ℝ) (l : 1 ≤ y) : -C.f p y ≤ C.f (!p) y := by
    have g := e.gap l
    cases p <;> simp [Curves.f] <;> linarith
  have step (p : Bool) (y : ℝ) (l : t ≤ y) (r : y ≤ t+1) : C.f p y ≤ C.f p t := by
    apply stepLe e p lo l
    intro z hz
    exact (gap p t (by linarith)).trans
      (h (!p) z t (by linarith [hz.1]) (by linarith [hz.2]) le_rfl)
  intro p x y xl le yh
  rcases le_total y t with a|a
  · exact h p x y xl le a
  rcases le_total x t with b|b
  · exact (step p y a yh).trans (h p x t xl b le_rfl)
  apply stepLe e p (lo.trans b) le
  intro z hz
  exact (gap p x xl).trans ((step (!p) x b (le.trans yh)).trans
    (h (!p) z t (by linarith [hz.1]) (by linarith [hz.2]) le_rfl))

theorem GlobalLaw.anti (e : GlobalLaw C) (p : Bool) (lo : 1 ≤ x) (le : x ≤ y) :
    C.f p y ≤ C.f p x := by
  have induct (n : ℕ) : Anti C (2+n) := by
    induction n with
    | zero =>
      intro p a b l u top
      exact decreasing e.chart p _ _ l u (by push_cast at top;linarith)
    | succ n ih =>
      rw [Nat.cast_succ,← add_assoc]
      exact rise e (by simp) ih
  exact induct ⌈y⌉₊ p x y lo le (by linarith only [Nat.le_ceil y])

theorem GlobalLaw.leTwo (e : GlobalLaw C) (lo : 1 ≤ x) : G C x ≤ 2 :=
  (e.gAnti le_rfl lo).trans_eq (e.seed le_rfl (by norm_num))

theorem expFour : exp 4 ≤ 100 := by
  have z := pow_le_pow_left₀ (exp_pos 1).le expHi.le 4
  rw [← exp_nat_mul] at z
  norm_num at z
  linarith only [z]

theorem GlobalLaw.exponential (e : GlobalLaw C) (lo : 1 ≤ x) :
    G C x ≤ 200*exp (-x) := by
  have base (u : ℝ) (l : 1 ≤ u) (h : u ≤ 4) : G C u ≤ 200*exp (-u) := by
    apply (e.leTwo l).trans
    rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
    linarith only [expFour,exp_le_exp.mpr h]
  have induct (n : ℕ) (u : ℝ) (l : 1 ≤ u) (h : u ≤ 4+n) : G C u ≤ 200*exp (-u) := by
    induction n generalizing u with
    | zero => exact base u l (by push_cast at h;linarith)
    | succ n ih =>
      rcases le_total u 4 with small|large
      · exact base u l small
      rw [Nat.cast_succ] at h
      have step := ih (u-1) (by linarith) (by linarith)
      rw [show -(u-1)=1+ -u by ring,exp_add] at step
      have cmp : exp 1 ≤ u-1 := by linarith only [expHi,large]
      apply le_of_mul_le_mul_left _ (show 0 < u-1 by linarith)
      apply (e.contract (by linarith : 2 ≤ u)).trans
      linarith only [step,mul_le_mul_of_nonneg_right cmp (exp_pos (-u)).le]
  exact induct ⌈x⌉₊ x lo (by linarith only [Nat.le_ceil x])

theorem GlobalLaw.balance (e : GlobalLaw C) (cp : 0 < c)
    (limit : Tendsto (fun y => c*C.U y) atTop (𝓝 1)) (l : 1 ≤ x) :
    c*C.L x ≤ 1 ∧ 1 ≤ c*C.U x := by
  constructor
  · apply ge_of_tendsto limit
    filter_upwards [eventually_ge_atTop x] with y h
    have t : -C.L y ≤ -C.L x := e.anti false l h
    exact mul_le_mul_of_nonneg_left ((neg_le_neg_iff.mp t).trans (e.gap (l.trans h))) cp.le
  apply le_of_tendsto limit
  filter_upwards [eventually_ge_atTop x] with y h
  exact mul_le_mul_of_nonneg_left (e.anti true l h) cp.le

theorem GlobalLaw.flat (e : GlobalLaw C) (l : 1 ≤ x) (u : x ≤ 3) :
    x*C.U x = 2 := by
  rcases le_total x 2 with small|large
  · exact e.chart.upper _ l small
  have h := e.upper 2 x le_rfl large
  have zero : (∫ z in (2:ℝ)-1..x-1, C.L z) = 0 := by
    have m : (∫ z in (2:ℝ)-1..x-1, C.L z) = ∫ _ in (2:ℝ)-1..x-1, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro z hz
      rw [uIcc_of_le (show 2-1 ≤ x-1 by linarith)] at hz
      exact e.chart.lower _ (by linarith [hz.1]) (by linarith [hz.2])
    rw [m]
    simp
  rw [zero,e.chart.upper _ (by norm_num) le_rfl] at h
  exact sub_eq_zero.mp h

#print axioms GlobalLaw.shift
#print axioms GlobalLaw.anti
#print axioms GlobalLaw.leTwo
#print axioms expFour
#print axioms GlobalLaw.exponential
#print axioms GlobalLaw.balance
#print axioms GlobalLaw.flat
end Gap287.G41.Rosser
