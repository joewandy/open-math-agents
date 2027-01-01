import G41SieveShape

/-! Derive all required trapezoid inequalities from the exact delay.
Interior knots on the lower curve never straddle the corner at 2. -/
noncomputable section
namespace Gap287.G41.Price
open Set Real MeasureTheory
set_option maxHeartbeats 3600000

private lemma integratePoly (a b u v w : ℝ) :
    (∫ t in a..b, u+v*t^1+w*t^2) =
    (b-a)*u + v*(b^2-a^2)/2 + w*(b^3-a^3)/3 := by
  have h : IntervalIntegrable (fun t : ℝ => v*t^1) MeasureTheory.volume a b :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have k : IntervalIntegrable (fun t : ℝ => w*t^2) MeasureTheory.volume a b :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_add (intervalIntegrable_const.add h) k,
    intervalIntegral.integral_add intervalIntegrable_const h,intervalIntegral.integral_const,
    smul_eq_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    integral_pow,integral_pow]
  norm_num
  ring

private lemma integrateWeight (a b : ℝ) :
    (∫ t in a..b, 2*(b-a)*(t-a)*(b-t)) = (b-a)*((b-a)^3/3) := by
  have eq : (fun t : ℝ => 2*(b-a)*(t-a)*(b-t)) =
      (fun t : ℝ => -2*(b-a)*a*b + (2*(b-a)*(a+b))*t^1 + (-2*(b-a))*t^2) := by
    funext t
    ring
  rw [eq,integratePoly]
  ring

private lemma integrateError {f : ℝ → ℝ} (c : Continuous f) (a b : ℝ) :
    (∫ t in a..b, chordError f a t b) =
      (b-a)*((b-a)*(f a+f b)/2-(∫ t in a..b, f t)) := by
  have eq : (fun t => chordError f a t b) =
      (fun t => (b*f a-a*f b+(f b-f a)*t^1+0*t^2)-(b-a)*f t) := by
    funext t
    unfold chordError
    ring
  rw [eq,intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      ((c.intervalIntegrable _ _).const_mul _),
    integratePoly,intervalIntegral.integral_const_mul]
  ring

variable {C : Curves}

theorem trapezoid (d : SieveLaw C) (p : Bool) (a b : ℝ)
    (l : 1 ≤ a) (m : a < b) (h : b ≤ 10) (side : b ≤ 2 ∨ 2 ≤ a) :
    let e := (b-a)*(C.f p a+C.f p b)/2 - (∫ t in a..b, C.f p t)
    0 ≤ e ∧ e ≤ (b-a)^3/3 := by
  have c := curveCont d p
  have ci : Continuous (fun t => chordError (C.f p) a t b) := by
    unfold chordError
    fun_prop
  have lo : (∫ _ in a..b, (0:ℝ)) ≤ ∫ t in a..b, chordError (C.f p) a t b :=
    intervalIntegral.integral_mono_on m.le intervalIntegrable_const
      (ci.intervalIntegrable _ _) (fun _ ht => (curvature d p l ht.1 ht.2 h side).1)
  have hi : (∫ t in a..b, chordError (C.f p) a t b) ≤ ∫ t in a..b, 2*(b-a)*(t-a)*(b-t) :=
    intervalIntegral.integral_mono_on m.le (ci.intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (fun _ ht => (curvature d p l ht.1 ht.2 h side).2)
  rw [integrateError c] at lo hi
  rw [integrateWeight] at hi
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_zero] at lo
  exact ⟨nonneg_of_mul_nonneg_right lo (sub_pos.mpr m),
    le_of_mul_le_mul_left hi (sub_pos.mpr m)⟩

private lemma sample (d : SieveLaw C) (p : Bool) (i : ℕ)
    (l : 2*H < i) (u : i ≤ 10*H) :
    let j := i-H
    let s := 2*((i-1:ℕ):ℝ)*C.f p (knot (i-1)) -
      C.f (!p) (knot (j-1)) - C.f (!p) (knot j)
    s ≤ 2*(i:ℝ)*C.f p (knot i) ∧ 2*(i:ℝ)*C.f p (knot i) ≤ s + ε := by
  let j := i-H
  let a := knot (j-1)
  let b := knot j
  have z : H = 320 := rfl
  have ih : (i:ℝ) ≤ 3200 := by exact_mod_cast (show i ≤ 3200 by omega)
  have il : (641:ℝ) ≤ i := by exact_mod_cast (show 641 ≤ i by omega)
  have ie : ((i-1:ℕ):ℝ) = (i:ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  have je : (j:ℝ) = (i:ℝ)-320 := by
    unfold j
    rw [Nat.cast_sub (by omega),z]
    norm_num
  have je' : ((j-1:ℕ):ℝ) = (j:ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  have k (n : ℕ) : knot n = (n:ℝ)/320 := by norm_num [knot,H]
  have ea : a = ((j-1:ℕ):ℝ)/320 := k _
  have eb : b = (j:ℝ)/320 := k _
  have e₁ : knot (i-1) - 1 = a := by linarith only [k (i-1),ea,ie,je,je']
  have e₂ : knot i - 1 = b := by linarith only [k i,eb,je]
  have e₃ : b - a = 1/320 := by linarith only [ea,eb,je']
  have al : 1 ≤ a := by linarith only [ea,je,je',il]
  have bh : b ≤ 10 := by linarith only [eb,je,ih]
  have side : b ≤ 2 ∨ 2 ≤ a := by
    rcases le_or_gt j 640 with h|h
    · left
      have : (j:ℝ) ≤ 640 := by exact_mod_cast h
      linarith only [this,eb]
    · right
      have : (640:ℝ) ≤ ((j-1:ℕ):ℝ) := by exact_mod_cast (show 640 ≤ j-1 by omega)
      linarith only [this,ea]
  have cl : cutoff p ≤ knot (i-1) := by cases p <;> norm_num [cutoff] <;> linarith
  have dl := delay d p cl (show knot (i-1) ≤ knot i by linarith) (by linarith [k i])
  rw [e₁,e₂] at dl
  obtain ⟨el,eu⟩ := trapezoid d (!p) a b al (by linarith) bh side
  have e : knot (i-1) = ((i-1:ℕ):ℝ)/320 := by norm_num [knot,H]
  have e' : knot i = (i:ℝ)/320 := by norm_num [knot,H]
  rw [e₃] at el eu
  have eq : 2*(i:ℝ)*C.f p (knot i) =
      2*((i-1:ℕ):ℝ)*C.f p (knot (i-1)) - 640*(∫ t in a..b, C.f (!p) t) := by
    linarith only [dl,congrArg (fun t => t*C.f p (knot i)) e',
      congrArg (fun t => t*C.f p (knot (i-1))) e]
  have eps : ε = 2/(3*(320:ℝ)^2) := by norm_num [ε,H]
  change 2*((i-1:ℕ):ℝ)*C.f p (knot (i-1)) - C.f (!p) a - C.f (!p) b ≤
      2*(i:ℝ)*C.f p (knot i) ∧ 2*(i:ℝ)*C.f p (knot i) ≤
      2*((i-1:ℕ):ℝ)*C.f p (knot (i-1)) - C.f (!p) a - C.f (!p) b + ε
  constructor <;> linarith only [el,eu,eq,eps]

theorem panels (d : SieveLaw C) : Panels C := by
  constructor
  · intro i l h
    have lo : (H:ℝ) ≤ i := by exact_mod_cast l
    have hi : (i:ℝ) ≤ 2*H := by exact_mod_cast h
    have hp : 0 < (H:ℝ) := by norm_num [H]
    have il : 1 ≤ knot i := (one_le_div hp).mpr lo
    have ih : knot i ≤ 2 := (div_le_iff₀ hp).mpr hi
    refine ⟨?_,d.lower _ (zero_le_one.trans il) ih⟩
    have q := d.upper _ il ih
    have e : (H:ℝ)*knot i = i := mul_div_cancel₀ _ hp.ne'
    linarith only [congrArg (fun t => (H:ℝ)*t) q,congrArg (fun t => t*C.U (knot i)) e]
  · intro i l h
    obtain ⟨a,b⟩ := sample d true i l h
    obtain ⟨c,e⟩ := sample d false i l h
    simp only [Curves.f,Bool.not_true,Bool.not_false,if_true,Bool.false_eq_true,
      if_false] at a b c e
    dsimp only
    exact ⟨by linarith only [a],by linarith only [b],by linarith only [e],by linarith only [c]⟩

#print axioms trapezoid
#print axioms panels
end Gap287.G41.Price
