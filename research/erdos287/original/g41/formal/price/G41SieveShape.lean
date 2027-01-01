import G41SieveLaw

/-! Monotonicity, first differences and two-sided chord errors for the
continuous sieve curves, deduced from the same two defining delays. -/
noncomputable section
namespace Gap287.G41.Price
open Set MeasureTheory
set_option maxHeartbeats 3200000

variable {C : Curves} {x y a b t : ℝ}

private def Decreasing (C : Curves) (m : ℝ) : Prop :=
  ∀ p x y, 1 ≤ x → x ≤ y → y ≤ m → C.f p y ≤ C.f p x

private lemma gapAdd (d : SieveLaw C) (p : Bool) (l : 1 ≤ x) (u : x ≤ 10) :
    0 ≤ C.f p x + C.f (!p) x := by
  have q := gapNonneg d x l u
  cases p <;> simp [Curves.f] <;> linarith

private lemma firstUnit (d : SieveLaw C) : Decreasing C 2 := by
  intro p x y l m h
  cases p
  · simp only [Curves.f,Bool.false_eq_true,if_false]
    rw [d.lower x (by linarith) (by linarith),d.lower y (by linarith) h]
  · change C.U y ≤ C.U x
    have ex : C.U x = 2/x := by
      rw [eq_div_iff (by linarith),mul_comm,d.upper x l (by linarith)]
    have ey : C.U y = 2/y := by
      rw [eq_div_iff (by linarith),mul_comm,d.upper y (by linarith) h]
    rw [ex,ey]
    exact div_le_div_of_nonneg_left (by norm_num) (by linarith) m

private lemma stepLe (d : SieveLaw C) (p : Bool)
    (l : 2 ≤ x) (m : x ≤ y) (h : y ≤ 10)
    (k : ∀ z ∈ Icc (x-1) (y-1), - C.f p x ≤ C.f (!p) z) :
    C.f p y ≤ C.f p x := by
  have q := delay d p (show cutoff p ≤ x by cases p <;> norm_num [cutoff] <;> linarith) m h
  have t : (∫ _ in x-1..y-1, - C.f p x) ≤ ∫ z in x-1..y-1, C.f (!p) z :=
    intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      ((curveCont d _).intervalIntegrable _ _) k
  rw [intervalIntegral.integral_const,smul_eq_mul] at t
  apply le_of_mul_le_mul_left _ (show 0 < y by linarith)
  linarith only [t,q]

private lemma advance (d : SieveLaw C) (lo : 2 ≤ t) (hi : t+1 ≤ 10)
    (h : Decreasing C t) : Decreasing C (t+1) := by
  have start (p : Bool) (v : ℝ) (vl : t ≤ v) (vu : v ≤ t+1) :
      C.f p v ≤ C.f p t := by
    apply stepLe d p lo vl (vu.trans hi)
    intro z hz
    have j := h (!p) z t (by linarith [hz.1]) (by linarith [hz.2]) le_rfl
    linarith only [j,gapAdd d p (show 1 ≤ t by linarith) (by linarith)]
  intro p x y l m u
  rcases le_total y t with a|a
  · exact h p x y l m a
  rcases le_total x t with b|b
  · exact (start p y a u).trans (h p x t l b le_rfl)
  apply stepLe d p (lo.trans b) m (u.trans hi)
  intro z hz
  have j := h (!p) z t (by linarith [hz.1]) (by linarith [hz.2]) le_rfl
  linarith only [j,start (!p) x b (m.trans u),gapAdd d p l (m.trans (u.trans hi))]

theorem decreasing (d : SieveLaw C) (p : Bool) (x y : ℝ)
    (l : 1 ≤ x) (m : x ≤ y) (h : y ≤ 10) : C.f p y ≤ C.f p x := by
  have induct (n : ℕ) (hn : n ≤ 8) : Decreasing C (2+n) := by
    induction n with
    | zero => simpa using firstUnit d
    | succ n ih =>
      have q : (n:ℝ)+1 ≤ 8 := by exact_mod_cast hn
      rw [Nat.cast_succ,← add_assoc]
      exact advance d (by linarith) (by linarith) (ih (by omega))
  exact induct 8 le_rfl p x y l m (by norm_num; exact h)

theorem lowerNonneg (d : SieveLaw C) (x : ℝ) (l : 1 ≤ x) (u : x ≤ 10) :
    0 ≤ C.L x := by
  have h : -C.L x ≤ -C.L 1 := decreasing d false 1 x le_rfl l u
  rw [d.lower 1 (by norm_num) (by norm_num)] at h
  linarith

private lemma atMostTwo (d : SieveLaw C) (p : Bool) (l : 1 ≤ x) (u : x ≤ 10) :
    C.f p x ≤ 2 := by
  apply (decreasing d p 1 x le_rfl l u).trans
  cases p
  · change -C.L 1 ≤ 2
    rw [d.lower _ (by norm_num) (by norm_num)]
    norm_num
  · change C.U 1 ≤ 2
    linarith only [d.upper 1 le_rfl (by norm_num)]

private lemma shiftAnti (d : SieveLaw C) (p : Bool) (l : cutoff p ≤ x) (m : x ≤ y)
    (u : y ≤ 10) : C.f (!p) (y-1) ≤ C.f (!p) (x-1) := by
  rcases le_total 2 x with a|a
  · exact decreasing d (!p) _ _ (by linarith) (by linarith) (by linarith)
  cases p
  · change 2 ≤ x at l
    exact decreasing d true _ _ (by linarith) (by linarith) (by linarith)
  · change 1 ≤ x at l
    change - C.L (y-1) ≤ - C.L (x-1)
    rw [d.lower (x-1) (by linarith) (by linarith)]
    rcases le_total y 2 with b|b
    · rw [d.lower (y-1) (by linarith) (by linarith)]
    · exact neg_le_neg (lowerNonneg d _ (by linarith) (by linarith))

private lemma averaged (d : SieveLaw C) (p : Bool) (l : cutoff p ≤ x) (m : x ≤ y)
    (u : y ≤ 10) :
    ∃ z, C.f (!p) (y-1) ≤ z ∧ z ≤ C.f (!p) (x-1) ∧
      y*C.f p y - x*C.f p x = -(y-x)*z := by
  rcases m.eq_or_lt with rfl|lt
  · exact ⟨C.f (!p) (x-1),le_rfl,le_rfl,by ring⟩
  let I := ∫ t in x-1..y-1, C.f (!p) t
  have t₁ : (∫ _ in x-1..y-1, C.f (!p) (y-1)) ≤ I := by
    apply intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      ((curveCont d _).intervalIntegrable _ _)
    intro t ht
    simpa only [add_sub_cancel_right] using shiftAnti d p (x := t+1)
      (l.trans (by linarith [ht.1])) (by linarith [ht.2]) u
  have t₂ : I ≤ ∫ _ in x-1..y-1, C.f (!p) (x-1) := by
    apply intervalIntegral.integral_mono_on (by linarith)
      ((curveCont d _).intervalIntegrable _ _) intervalIntegrable_const
    intro t ht
    simpa only [add_sub_cancel_right] using shiftAnti d p (y := t+1)
      l (by linarith [ht.1]) (by linarith [ht.2])
  rw [intervalIntegral.integral_const,smul_eq_mul] at t₁ t₂
  have z : 0 < y-x := sub_pos.mpr lt
  refine ⟨I/(y-x),(le_div_iff₀ z).mpr (by linarith only [t₁]),
    (div_le_iff₀ z).mpr (by linarith only [t₂]),?_⟩
  rw [delay d p l m u,neg_mul,mul_div_cancel₀ _ z.ne']

private lemma lipEarly (d : SieveLaw C) (p : Bool) (l : 1 ≤ x) (m : x ≤ y)
    (u : y ≤ 2) : C.f p x - C.f p y ≤ 2*(y-x) := by
  cases p
  · change -C.L x - (- C.L y) ≤ _
    rw [d.lower x (by linarith) (m.trans u),d.lower y (by linarith) u]
    linarith
  · change C.U x - C.U y ≤ _
    have h : y*(C.U x - C.U y) = (y-x)*C.U x := by
      linarith only [d.upper x l (m.trans u), d.upper y (l.trans m) u]
    have k : C.U x ≤ 2 := atMostTwo d true l (by linarith)
    apply le_of_mul_le_mul_left _ (show 0 < y by linarith)
    rw [h]
    nlinarith [mul_le_mul_of_nonneg_left k (sub_nonneg.mpr m)]

private lemma lipLate (d : SieveLaw C) (p : Bool) (l : 2 ≤ x) (m : x ≤ y)
    (u : y ≤ 10) : C.f p x - C.f p y ≤ 2*(y-x) := by
  have cl : cutoff p ≤ x := by cases p <;> norm_num [cutoff] <;> linarith
  obtain ⟨z,_,zh,e⟩ := averaged d p cl m u
  have le : C.f p x + z ≤ 4 := by
    linarith only [zh,atMostTwo d (!p) (x := x-1) (by linarith) (by linarith),
      atMostTwo d p (x := x) (by linarith) (m.trans u)]
  apply le_of_mul_le_mul_left _ (show 0 < y by linarith)
  linarith only [mul_le_mul_of_nonneg_right
    (le.trans (show 4 ≤ 2*y by linarith)) (sub_nonneg.mpr m),e]

theorem firstDifference (d : SieveLaw C) (p : Bool) (l : 1 ≤ x) (m : x ≤ y)
    (u : y ≤ 10) : C.f p x - C.f p y ≤ 2*(y-x) := by
  rcases le_total 2 x with a|a
  · exact lipLate d p a m u
  rcases le_total y 2 with b|b
  · exact lipEarly d p l m b
  linarith only [lipEarly d p l a le_rfl,lipLate d p le_rfl b u]

def chordError (f : ℝ → ℝ) (a x b : ℝ) :=
  (b-x)*f a + (x-a)*f b - (b-a)*f x

private lemma excess (d : SieveLaw C) (p : Bool) (l : cutoff p ≤ a)
    (ax : a ≤ x) (xb : x ≤ b) (u : b ≤ 10) :
    0 ≤ chordError (C.f p) a x b ∧
    (2 ≤ a → chordError (C.f p) a x b ≤ 2*(b-a)*(x-a)*(b-x)) := by
  obtain ⟨v,vl,vu,ve⟩ := averaged d p l ax (xb.trans u)
  obtain ⟨w,wl,wu,we⟩ := averaged d p (l.trans ax) xb u
  have eq : x * chordError (C.f p) a x b =
      (x-a)*(b-x)*(C.f p a - C.f p b + (v-w)) := by
    unfold chordError
    linarith only [congrArg (fun z => z*(b-x)) ve,congrArg (fun z => z*(x-a)) we]
  have al : 1 ≤ a := by cases p <;> norm_num [cutoff] at l <;> linarith
  have xp : 0 < x := by linarith
  have bp := mul_nonneg (sub_nonneg.mpr ax) (sub_nonneg.mpr xb)
  have decr := decreasing d p a b al (ax.trans xb) u
  refine ⟨?_,?_⟩
  · apply nonneg_of_mul_nonneg_right _ xp
    rw [eq]
    exact mul_nonneg bp (by linarith only [decr,vl,wu])
  intro aa
  have ub : C.f p a - C.f p b + (v-w) ≤ 4*(b-a) := by
    linarith only [firstDifference d p al (ax.trans xb) u,vu,wl,
      firstDifference d (!p) (x:=a-1) (y:=b-1) (by linarith) (by linarith) (by linarith)]
  have ub' : 4*(b-a) ≤ 2*(b-a)*x := by
    nlinarith [mul_nonneg (sub_nonneg.mpr (ax.trans xb)) (show 0 ≤ x-2 by linarith)]
  apply le_of_mul_le_mul_left _ xp
  rw [eq]
  linarith only [mul_le_mul_of_nonneg_left (ub.trans ub') bp]

theorem regular (d : SieveLaw C) : Regular C := by
  refine ⟨curveCont d,lowerNonneg d,decreasing d,?_⟩
  intro p a x b l ax xb u
  exact sub_nonneg.mp (excess d p l ax xb u).1

theorem curvature (d : SieveLaw C) (p : Bool) (l : 1 ≤ a)
    (ax : a ≤ x) (xb : x ≤ b) (u : b ≤ 10) (side : b ≤ 2 ∨ 2 ≤ a) :
    0 ≤ chordError (C.f p) a x b ∧
      chordError (C.f p) a x b ≤ 2*(b-a)*(x-a)*(b-x) := by
  rcases side with small|large
  · have pn := mul_nonneg (mul_nonneg
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sub_nonneg.mpr (ax.trans xb)))
      (sub_nonneg.mpr ax)) (sub_nonneg.mpr xb)
    cases p
    · simp only [chordError,Curves.f,Bool.false_eq_true,if_false,
        d.lower b (by linarith) small,d.lower a (by linarith) (by linarith),
        d.lower x (by linarith) (by linarith),neg_zero,mul_zero,add_zero,sub_zero]
      exact ⟨le_rfl,pn⟩
    · have q : a*x*b * chordError (C.f true) a x b = 2*(b-a)*(x-a)*(b-x) := by
        simp only [chordError,Curves.f,if_true]
        linarith only [congrArg (fun t => t*(b-x)*x*b) (d.upper a l (by linarith)),
          congrArg (fun t => t*(x-a)*a*x) (d.upper b (by linarith) small),
          congrArg (fun t => t*(b-a)*a*b) (d.upper x (by linarith) (by linarith))]
      have z : 1 ≤ a*x*b := one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le l (l.trans ax)) ((l.trans ax).trans xb)
      have nn := nonneg_of_mul_nonneg_right (q.symm ▸ pn : 0 ≤ a*x*b * chordError (C.f true) a x b)
        (zero_lt_one.trans_le z)
      exact ⟨nn,by rw [← q]; exact le_mul_of_one_le_left nn z⟩
  · have cl : cutoff p ≤ a := by cases p <;> norm_num [cutoff] <;> linarith
    have t := excess d p cl ax xb u
    exact ⟨t.1,t.2 large⟩

#print axioms decreasing
#print axioms lowerNonneg
#print axioms firstDifference
#print axioms regular
#print axioms curvature
end Gap287.G41.Price
