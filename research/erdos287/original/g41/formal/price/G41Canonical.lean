import G41SieveLaw

/-! Construct the normalized curves by eight applications of the delay.
Every pair satisfying the law agrees on the whole integration interval. -/
noncomputable section
namespace Gap287.G41.Price
open Set Real MeasureTheory
set_option maxHeartbeats 2500000

private def primitiveC (f : ℝ → ℝ) (x : ℝ) := ∫ t in 1..x, f t

private def liftC (f : ℝ → ℝ) (x : ℝ) := primitiveC f (max 1 (x-1))

private def iterate (C : Curves) : Curves where
  U x := (2+liftC C.L x)/max 1 x
  L x := liftC C.U x/max 1 x

private def stage : ℕ → Curves
  | 0 => ⟨fun x => 2/max 1 x,fun _ => 0⟩
  | n+1 => iterate (stage n)

def canonical : Curves := stage 8

private lemma liftContinuous {f : ℝ → ℝ} (h : Continuous f) : Continuous (liftC f) := by
  have cont : Continuous (primitiveC f) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have q : HasDerivAt (primitiveC f) (f x) x :=
      intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
        h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt
    exact q.continuousAt
  exact cont.comp (show Continuous (fun x : ℝ => max 1 (x-1)) by fun_prop)

private lemma stageCont (n : ℕ) : Continuous (stage n).U ∧ Continuous (stage n).L := by
  have mp (x : ℝ) : max 1 x ≠ 0 := (zero_lt_one.trans_le (le_max_left _ _)).ne'
  induction n with
  | zero =>
    exact ⟨continuous_const.div (continuous_const.max continuous_id) mp,continuous_const⟩
  | succ n ih =>
    exact ⟨(continuous_const.add (liftContinuous ih.2)).div (continuous_const.max continuous_id) mp,
      (liftContinuous ih.1).div (continuous_const.max continuous_id) mp⟩

private lemma shortLift (f : ℝ → ℝ) {x : ℝ} (h : x ≤ 2) : liftC f x = 0 := by
  simp [liftC,primitiveC,max_eq_left (show x-1 ≤ 1 by linarith)]

private lemma liftEq {f g : ℝ → ℝ} {b x : ℝ}
    (h : ∀ t, 1 ≤ t → t ≤ b → f t = g t) (lb : 1 ≤ b) (u : x ≤ b+1) :
    liftC f x = liftC g x := by
  unfold liftC primitiveC
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (le_max_left _ _)] at ht
  exact h t ht.1 (ht.2.trans (max_le lb (by linarith)))

private def Same (C E : Curves) (b : ℝ) :=
  ∀ x, 1 ≤ x → x ≤ b → C.U x = E.U x ∧ C.L x = E.L x

private lemma extend {C E : Curves} {b : ℝ} (h : Same C E b) (lb : 1 ≤ b) :
    Same (iterate C) (iterate E) (b+1) := by
  intro x _ u
  simp only [iterate,liftEq (fun t l k => (h t l k).1) lb u,
    liftEq (fun t l k => (h t l k).2) lb u,and_self]

private lemma stable (n : ℕ) : Same (iterate (stage n)) (stage n) (2+n) := by
  induction n with
  | zero =>
    intro x _ u
    have xu : x ≤ 2 := by simpa using u
    simp only [stage,iterate,shortLift _ xu,add_zero,zero_div,and_self]
  | succ n ih =>
    rw [Nat.cast_succ,← add_assoc]
    exact extend ih (by linarith [Nat.cast_nonneg (α := ℝ) n])

private lemma fixedCanonical : Same (iterate canonical) canonical 10 := by
  have h := stable 8
  norm_num at h
  exact h

private lemma formula {C : Curves} {x : ℝ} (l : 1 ≤ x) (u : x ≤ 10)
    (h : Same (iterate C) C 10) :
    x*C.U x = 2+liftC C.L x ∧ x*C.L x = liftC C.U x := by
  obtain ⟨a,b⟩ := h x l u
  simp only [iterate,max_eq_right l] at a b
  have nz : x ≠ 0 := by linarith
  rw [← a,← b]
  exact ⟨mul_div_cancel₀ _ nz,mul_div_cancel₀ _ nz⟩

private lemma liftDifference {f : ℝ → ℝ} (c : Continuous f) {x y : ℝ}
    (xl : 2 ≤ x) (m : x ≤ y) :
    liftC f y - liftC f x = ∫ t in x-1..y-1, f t := by
  unfold liftC primitiveC
  rw [max_eq_right (show 1 ≤ y-1 by linarith),max_eq_right (show 1 ≤ x-1 by linarith)]
  have h := intervalIntegral.integral_add_adjacent_intervals
    (c.intervalIntegrable (μ := MeasureTheory.volume) 1 (x-1)) (c.intervalIntegrable _ (y-1))
  linarith only [h]

theorem canonicalLaw : SieveLaw canonical := by
  obtain ⟨uc,lc⟩ := stageCont 8
  have q := fixedCanonical
  refine ⟨uc,lc,?_,?_,?_,?_⟩
  · intro x l u
    rw [(formula l (by linarith) q).1,shortLift _ u,add_zero]
  · intro x _ u
    change liftC (stage 7).U x / max 1 x = 0
    rw [shortLift _ u,zero_div]
  · intro x y l m u
    rw [(formula (by linarith) u q).1,(formula (by linarith) (m.trans u) q).1,
      add_sub_add_left_eq_sub]
    exact liftDifference lc l m
  · intro x y l m u
    rw [(formula (by linarith) u q).2,(formula (by linarith) (m.trans u) q).2]
    exact liftDifference uc l m

private lemma lawFixed {C : Curves} (d : SieveLaw C) : Same (iterate C) C 10 := by
  intro x l u
  have nz : x ≠ 0 := by linarith
  simp only [iterate,max_eq_right l,div_eq_iff nz]
  rcases le_or_gt x 2 with small|large
  · rw [shortLift _ small,shortLift _ small,d.lower x (by linarith) small]
    constructor
    · linarith only [d.upper x l small]
    · ring
  have h := d.first 2 x le_rfl large.le u
  have k := d.second 2 x le_rfl large.le u
  rw [show (2:ℝ)-1=1 by norm_num,d.upper 2 (by norm_num) le_rfl] at h
  rw [show (2:ℝ)-1=1 by norm_num,d.lower 2 (by norm_num) le_rfl] at k
  unfold liftC primitiveC
  rw [max_eq_right (show 1 ≤ x-1 by linarith)]
  constructor <;> linarith only [h,k]

theorem unique {C : Curves} (d : SieveLaw C) (x : ℝ) (l : 1 ≤ x) (u : x ≤ 10) :
    C.U x = canonical.U x ∧ C.L x = canonical.L x := by
  have matchStage (n : ℕ) (hn : n ≤ 8) : Same C (stage n) (2+n) := by
    induction n with
    | zero =>
      intro t tl th
      have tu : t ≤ 2 := by simpa using th
      simp only [stage,max_eq_right tl,d.lower t (by linarith) tu,and_true]
      rw [eq_div_iff (by linarith),mul_comm,d.upper t tl tu]
    | succ n ih =>
      rw [Nat.cast_succ,← add_assoc]
      intro t tl th
      have : (n:ℝ)+1 ≤ 8 := by exact_mod_cast hn
      obtain ⟨h,k⟩ := lawFixed d t tl (by linarith)
      rw [← h,← k]
      exact extend (ih (by omega)) (by linarith [Nat.cast_nonneg (α := ℝ) n]) t tl th
  exact matchStage 8 le_rfl x l (by norm_num; exact u)

#print axioms canonicalLaw
#print axioms unique
end Gap287.G41.Price
