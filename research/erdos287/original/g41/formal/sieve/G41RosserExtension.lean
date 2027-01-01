import G41RosserLaw

/-! Solve the delay system on the entire real line by stabilization on
successive intervals. The chart on [1,10] therefore uses exactly the
curves that control every recursive child. -/
noncomputable section
namespace Gap287.G41.Rosser
open Real Set Price MeasureTheory Filter
open scoped Topology
set_option maxHeartbeats 2200000

private def stepPart (a : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  (a + ∫ y in 1..max 1 (x-1), f y) / max 1 x

private def advance (C : Curves) : Curves := ⟨stepPart 2 C.L,stepPart 0 C.U⟩

private def stage : ℕ → Curves
  | 0 => ⟨fun x => 2 / max 1 x, fun _ => 0⟩
  | n+1 => advance (stage n)

def full : Curves :=
  ⟨fun x => (stage ⌈x⌉₊).U x, fun x => (stage ⌈x⌉₊).L x⟩

private def agree (C D : Curves) (b : ℝ) :=
  ∀ x, x ≤ b → C.U x = D.U x ∧ C.L x = D.L x

private theorem stepCont {f : ℝ → ℝ} (a : ℝ) (cf : Continuous f) :
    Continuous (stepPart a f) := by
  have p : Continuous (fun x => ∫ y in 1..x, f y) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (intervalIntegral.integral_hasDerivAt_right (cf.intervalIntegrable 1 x)
      cf.stronglyMeasurable.stronglyMeasurableAtFilter cf.continuousAt).continuousAt
  have t : Continuous (fun x : ℝ => max 1 (x-1)) := by fun_prop
  exact (continuous_const.add (p.comp t)).div (continuous_const.max continuous_id)
    (fun _ => (zero_lt_one.trans_le (le_max_left ..)).ne')

private theorem stageCont (n : ℕ) : Continuous (stage n).U ∧ Continuous (stage n).L := by
  induction n with
  | zero =>
    exact ⟨continuous_const.div (continuous_const.max continuous_id)
      (fun _ => (zero_lt_one.trans_le (le_max_left ..)).ne'),continuous_const⟩
  | succ n prev => exact ⟨stepCont _ prev.2,stepCont _ prev.1⟩

private theorem clock {f g : ℝ → ℝ} {b x : ℝ} (a : ℝ)
    (h : ∀ t, t ≤ b → f t = g t) (l : 1 ≤ b) (u : x ≤ b+1) :
    stepPart a f x = stepPart a g x := by
  have eq : (∫ y in 1..max 1 (x-1), f y) = ∫ y in 1..max 1 (x-1), g y := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (le_max_left _ _)] at ht
    exact h _ (ht.2.trans (max_le l (by linarith)))
  rw [stepPart,eq]
  rfl

private theorem advanceClock {C D : Curves} {b : ℝ} (h : agree C D b) (l : 1 ≤ b) :
    agree (advance C) (advance D) (b+1) := by
  intro x hx
  exact ⟨clock _ (fun t ht => (h t ht).2) l hx,clock _ (fun t ht => (h t ht).1) l hx⟩

private theorem stable (n : ℕ) : agree (stage (n+1)) (stage n) (2+(n:ℝ)) := by
  induction n with
  | zero =>
    intro x h
    simp [stage,advance,stepPart,max_eq_left (show x-1 ≤ 1 by push_cast at h;linarith)]
  | succ n ih =>
    rw [Nat.cast_succ,← add_assoc]
    exact advanceClock ih (by linarith [Nat.cast_nonneg (α := ℝ) n])

private theorem consistent {n m : ℕ} (le : n ≤ m) :
    agree (stage m) (stage n) (2+(n:ℝ)) := by
  induction m,le using Nat.le_induction with
  | base => exact fun _ _ => ⟨rfl,rfl⟩
  | succ m h ih =>
    intro x hx
    have t := stable m x (hx.trans (add_le_add le_rfl (Nat.cast_le.mpr h)))
    exact ⟨t.1.trans (ih x hx).1,t.2.trans (ih x hx).2⟩

private theorem held (n : ℕ) : agree (stage n) full (2+(n:ℝ)) := by
  intro x hx
  rcases le_total ⌈x⌉₊ n with a|a
  · exact consistent a _ (by linarith only [Nat.le_ceil x])
  have t := consistent a x hx
  exact ⟨t.1.symm,t.2.symm⟩

theorem fullContinuous : Continuous full.U ∧ Continuous full.L := by
  have localEq (x : ℝ) : ∃ n, (stage n).U =ᶠ[𝓝 x] full.U ∧
      (stage n).L =ᶠ[𝓝 x] full.L := by
    have h : x < 2 + (⌈x⌉₊ : ℝ) := by linarith only [Nat.le_ceil x]
    refine ⟨⌈x⌉₊,?_,?_⟩
    · filter_upwards [gt_mem_nhds h] with y hy
      exact (held _ _ hy.le).1
    filter_upwards [gt_mem_nhds h] with y hy
    exact (held _ _ hy.le).2
  constructor <;> apply continuous_iff_continuousAt.mpr <;> intro x
  · obtain ⟨n,u,_⟩ := localEq x
    exact (stageCont n).1.continuousAt.congr u
  obtain ⟨n,_,l⟩ := localEq x
  exact (stageCont n).2.continuousAt.congr l

private theorem fixed (x : ℝ) : full.U x = stepPart 2 full.L x ∧
    full.L x = stepPart 0 full.U x := by
  let n := ⌈x⌉₊
  have h : x ≤ 2 + (n:ℝ) + 1 := by unfold n;linarith only [Nat.le_ceil x]
  have t := advanceClock (held n) (by linarith [Nat.cast_nonneg (α := ℝ) n]) x h
  have u := held (n+1) x (by rw [Nat.cast_succ,← add_assoc];exact h)
  exact ⟨u.1.symm.trans t.1,u.2.symm.trans t.2⟩

private theorem changeStep {f : ℝ → ℝ} {x y : ℝ} (a : ℝ)
    (cf : Continuous f) (l : 2 ≤ x) (le : x ≤ y) :
    y*stepPart a f y - x*stepPart a f x = ∫ t in x-1..y-1, f t := by
  have xp : 1 ≤ x := by linarith
  rw [stepPart,stepPart,max_eq_right (show 1 ≤ y-1 by linarith),
    max_eq_right (show 1 ≤ x-1 by linarith),max_eq_right (xp.trans le),max_eq_right xp,
    mul_div_cancel₀ _ (zero_lt_one.trans_le (xp.trans le)).ne',
    mul_div_cancel₀ _ (zero_lt_one.trans_le xp).ne']
  have t := intervalIntegral.integral_add_adjacent_intervals
    (cf.intervalIntegrable (μ := MeasureTheory.volume) 1 (x-1)) (cf.intervalIntegrable _ (y-1))
  linarith only [t]

theorem fullLaw : GlobalLaw full := by
  have u (x y : ℝ) (l : 2 ≤ x) (h : x ≤ y) :
      y*full.U y-x*full.U x = ∫ t in x-1..y-1, full.L t := by
    rw [(fixed y).1,(fixed x).1,changeStep _ fullContinuous.2 l h]
  have d (x y : ℝ) (l : 2 ≤ x) (h : x ≤ y) :
      y*full.L y-x*full.L x = ∫ t in x-1..y-1, full.U t := by
    rw [(fixed y).2,(fixed x).2,changeStep _ fullContinuous.1 l h]
  refine ⟨⟨fullContinuous.1,fullContinuous.2,?_,?_,fun x y l h _ => u x y l h,
    fun x y l h _ => d x y l h⟩,u,d⟩
  · intro x l h
    rw [(fixed x).1,stepPart,max_eq_left (show x-1 ≤ 1 by linarith),
      intervalIntegral.integral_same,add_zero,max_eq_right l]
    exact mul_div_cancel₀ _ (zero_lt_one.trans_le l).ne'
  intro x _ h
  rw [(fixed x).2,stepPart,max_eq_left (show x-1 ≤ 1 by linarith),
    intervalIntegral.integral_same,add_zero,zero_div]

#print axioms fullContinuous
#print axioms fullLaw
end Gap287.G41.Rosser
