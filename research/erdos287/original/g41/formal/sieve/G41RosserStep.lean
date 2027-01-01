import G41RosserMass
import G41RosserEnvelope

/-! A finite version of L4 is sufficient. Combine L3 and L6 with the
actual sieve density to get the claimed numerical margin of L7. -/
noncomputable section
namespace Gap287.G41.Rosser
open Real Price MeasureTheory
set_option maxHeartbeats 3000000

def E : ℝ := 1/10^8

structure Profile (a : Bool → ℝ → ℝ) : Prop where
  continuous : ∀ up, Continuous (a up)
  anti : ∀ up, AntitoneOn (a up) (Set.Ici (cutoff up))
  bound : ∀ up s, cutoff up ≤ s → 0 ≤ a up s ∧ a up s ≤ 2000*h s
  drift : ∀ up s T, cutoff up ≤ s → radius up s-1 ≤ T →
    (∫ x in radius up s-1..T, a (!up) x) ≤ s*a up s - (radius up s-s)

def major (a : Bool → ℝ → ℝ) (up : Bool) (s : ℝ) := a up s + E*h s

variable {a : Bool → ℝ → ℝ} {up : Bool} {s T D z : ℝ}
variable {P : Finset ℕ} {g : ℕ → ℝ}

theorem watch (dom : cutoff up ≤ s) : cutoff (!up) ≤ radius up s-1 := by
  linarith only [(radiusFacts dom).2.2.1]

theorem Profile.range (f : Profile a) (dom : cutoff up ≤ s) :
    0 ≤ major a up s ∧ major a up s ≤ (2000+E)*h s := by
  obtain ⟨p,b⟩ := f.bound _ _ dom
  unfold major
  exact ⟨add_nonneg p (mul_nonneg (by norm_num [E]) (hPos s).le),
    by linarith only [b]⟩

theorem Profile.cont (f : Profile a) (up : Bool) : Continuous (major a up) :=
  (f.continuous up).add (continuous_const.mul hCont)

theorem Profile.monotone (f : Profile a) (dom : cutoff up ≤ s) :
    AntitoneOn (major a (!up)) (Set.Ici (radius up s-1)) := by
  intro x hx y hy le
  exact add_le_add (f.anti _ ((watch dom).trans hx) ((watch dom).trans hy) le)
    (mul_le_mul_of_nonneg_left (hAnti le) (by norm_num [E]))

theorem Kpos : 0 < K := by norm_num [K]

theorem Profile.integral (f : Profile a) (dom : cutoff up ≤ s) (lo : radius up s-1 ≤ T) :
    K^2 * (∫ x in radius up s-1..T, major a (!up) x) ≤
      s*a up s - (radius up s-s) +
        (0.99*E + (K^2-1)*(0.99*(2000+E))) * (s*h s) := by
  let r := radius up s
  have ci := (f.continuous (!up)).intervalIntegrable (μ := MeasureTheory.volume) (r-1) T
  have ih := hCont.intervalIntegrable (μ := MeasureTheory.volume) (r-1) T
  have lim : (∫ x in r-1..T, a (!up) x) ≤ ∫ x in r-1..T, 2000*h x := by
    apply intervalIntegral.integral_mono_on lo ci
      ((continuous_const.mul hCont).intervalIntegrable _ _)
    intro x hx
    exact (f.bound _ _ ((watch dom).trans hx.1)).2
  rw [intervalIntegral.integral_const_mul] at lim
  have step := L3integral dom lo
  have exactLimit := f.drift _ _ _ dom lo
  unfold major
  rw [intervalIntegral.integral_add ci (ih.const_mul E),
    intervalIntegral.integral_const_mul]
  unfold r at lim
  unfold K E
  linarith only [exactLimit,lim,step]

theorem Profile.margin (f : Profile a) (dom : cutoff up ≤ s) (lo : radius up s-1 ≤ T) :
    radius up s-s+81*(K-1)*(s*h s) +
      K*radius up s*((K-1)*major a (!up) (radius up s-1) +
        (K/radius up s)*(∫ x in radius up s-1..T, major a (!up) x)) ≤ s*major a up s := by
  have sp := zero_lt_one.trans_le (radiusFacts dom).1
  have rp := radiusPos dom
  have atom := mul_le_mul_of_nonneg_left (f.range (watch dom)).2 rp.le
  have qi := f.integral dom lo
  have collapse (x : ℝ) : K*radius up s*((K/radius up s)*x) = K^2*x := by
    field_simp
  rw [mul_add (K*radius up s),collapse,show major a up s = a up s + E*h s from rfl]
  unfold K E at qi atom ⊢
  linarith only [L3point dom,atom,qi,mul_pos sp (hPos s)]

theorem Density.atRadius (h0 : Density P g z) (zp : 0 < z)
    (level : D = s*z) (dom : cutoff up ≤ s) :
    s*miss P g (D/radius up s) ≤ K*radius up s*miss P g z := by
  obtain ⟨dp,yp,le⟩ := newBounds zp level dom
  have sp := zero_lt_one.trans_le (radiusFacts dom).1
  have r := radiusPos dom
  apply (mul_le_mul_of_nonneg_left (h0.ratio _ _ yp le le_rfl) sp.le).trans
  rw [level]
  apply le_of_eq
  field_simp

theorem Density.immediate (h0 : Density P g z) (zp : 0 < z) (level : D = s*z)
    (dom : cutoff up ≤ s) :
    s*(miss P g (D/radius up s)-miss P g z) ≤
      (radius up s-s+81*(K-1)*(s*h s))*miss P g z := by
  have mp := h0.pos z
  have sp := zero_lt_one.trans_le (radiusFacts dom).1
  rcases (radiusFacts dom).2.2.2 with e|⟨rfl,hi,e⟩
  · rw [e,level,mul_div_cancel_left₀ _ sp.ne',sub_self,sub_self,mul_zero,zero_add]
    exact mul_nonneg (mul_nonneg (by norm_num [K]) (mul_pos sp (hPos s)).le) mp.le
  have b := h0.atRadius zp level dom
  have paid : radius true s ≤ 81*(s*h s) := by
    linarith only [e,expLo,denominatorLow dom hi]
  have pos : 0 ≤ K-1 := by norm_num [K]
  linarith only [b,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left paid pos) mp.le]

theorem L7 (f : Profile a) (h0 : Density P g z) (zp : 0 < z) (level : D = s*z)
    (dom : cutoff up ≤ s) (lo : radius up s-1 ≤ T) :
    miss P g (D/radius up s) - miss P g z +
      miss P g (D/radius up s) * ((K-1)*major a (!up) (radius up s-1) +
        (K/radius up s)*(∫ x in radius up s-1..T, major a (!up) x)) ≤
      miss P g z * major a up s := by
  have sp := zero_lt_one.trans_le (radiusFacts dom).1
  have rp := radiusPos dom
  have qp : 0 ≤ (K-1)*major a (!up) (radius up s-1) +
      (K/radius up s)*(∫ x in radius up s-1..T, major a (!up) x) := by
    refine add_nonneg (mul_nonneg (by norm_num [K]) (f.range (watch dom)).1)
      (mul_nonneg (div_nonneg Kpos.le rp.le) (intervalIntegral.integral_nonneg lo ?_))
    intro x hx
    exact (f.range ((watch dom).trans hx.1)).1
  apply le_of_mul_le_mul_left _ sp
  linarith only [h0.immediate zp level dom,
    mul_le_mul_of_nonneg_right (h0.atRadius zp level dom) qp,
    mul_le_mul_of_nonneg_right (f.margin dom lo) (h0.pos z).le]

#print axioms watch
#print axioms Profile.range
#print axioms Profile.cont
#print axioms Profile.monotone
#print axioms Kpos
#print axioms Profile.integral
#print axioms Profile.margin
#print axioms Density.atRadius
#print axioms Density.immediate
#print axioms L7
end Gap287.G41.Rosser
