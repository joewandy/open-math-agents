import G41Physical

/-! Product of continuum prime measures on an unrestricted labelled
box, cut by a single interval for the product of its coordinates. -/
open MeasureTheory
open scoped ENNReal
namespace Gap287.G41.Reverse
set_option maxHeartbeats 6000000

/-- At each step integrate dp/log p on the original bin and divide both
product endpoints by p. The last step applies the interval restriction. -/
noncomputable def productMass (V : ℝ) : List ℕ → ℝ → ℝ → ℝ≥0∞
  | [], _, _ => 0
  | [a], l, r => ∫⁻ y in Set.Ioc l r,
      (physicalBin V a).indicator (fun z => ENNReal.ofReal (1/Real.log z)) y
  | a::b::x, l, r => ∫⁻ p in physicalBin V a, ENNReal.ofReal (1/Real.log p) *
      productMass V (b::x) (l/p) (r/p)

private lemma firstFactor (a : ℕ) {x : List ℕ} (h : x ≠ []) (t : ℝ) :
    (∫⁻ v in exponentBin a, ENNReal.ofReal (1/v) * rate x (t-v)) = rate (a::x) t := by
  cases x with
  | nil => exact (h rfl).elim
  | cons b x =>
    have m : MeasurableSet (exponentBin a) := measurableSet_Ico
    rw [← lintegral_indicator m,rate]
    apply lintegral_congr_ae
    apply ae_of_all
    intro v
    dsimp only
    by_cases e : v ∈ exponentBin a
    · rw [factor,Set.indicator_of_mem e,Set.indicator_of_mem e]
    · rw [factor,Set.indicator_of_notMem e,Set.indicator_of_notMem e,zero_mul]

private lemma oneProduct {V : ℝ} (vp : 0 < V) (a : ℕ) {l : ℝ} (lp : 0 < l) (r : ℝ) :
    productMass V [a] l r = ∫⁻ y in Set.Ioc l r,
      ENNReal.ofReal (1/V) * rate [a] (Real.log y/V) := by
  rw [productMass]
  apply setLIntegral_congr_fun measurableSet_Ioc
  intro y hy
  have yp := lp.trans hy.1
  dsimp only
  rw [rate,factor]
  by_cases e : y ∈ physicalBin V a
  · rw [Set.indicator_of_mem e,Set.indicator_of_mem ((physicalIff vp yp a).mp e),
      ← ENNReal.ofReal_mul (by positivity)]
    have u : 1/V*(1/(Real.log y/V)) = 1/Real.log y := by
      rw [one_div_div,← mul_div_assoc,one_div_mul_cancel vp.ne']
    rw [u]
  · rw [Set.indicator_of_notMem e,Set.indicator_of_notMem (mt (physicalIff vp yp a).mpr e),mul_zero]

private lemma converted {V l : ℝ} (vp : 0 < V) (lp : 0 < l) (r v : ℝ) (x : List ℕ) :
    ENNReal.ofReal (Real.exp (V*v)/v) * (∫⁻ w in
      Set.Ioc (l/Real.exp (V*v)) (r/Real.exp (V*v)),
      ENNReal.ofReal (1/V) * rate x (Real.log w/V)) =
    ∫⁻ y in Set.Ioc l r, ENNReal.ofReal (1/V) *
      (ENNReal.ofReal (1/v) * rate x (Real.log y/V-v)) := by
  rw [divideInterval (Real.exp_pos _),← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_congr_fun measurableSet_Ioc
  intro y hy
  have yp := lp.trans hy.1
  have z := Real.exp_pos (V*v)
  have e : Real.log (y/Real.exp (V*v))/V = Real.log y/V-v := by
    rw [Real.log_div yp.ne' z.ne',Real.log_exp,sub_div,mul_div_cancel_left₀ _ vp.ne']
  dsimp only
  rw [e,← mul_assoc,mul_comm (ENNReal.ofReal (Real.exp (V*v)/v)),
    ← ENNReal.ofReal_mul (one_div_pos.mpr z).le,← mul_div_assoc,
    one_div_mul_cancel z.ne',mul_left_comm]

private lemma swapped {V l r : ℝ} (a : ℕ) {x : List ℕ} (h : x ≠ []) :
    (∫⁻ v in exponentBin a, ∫⁻ y in Set.Ioc l r,
      ENNReal.ofReal (1/V) * (ENNReal.ofReal (1/v) * rate x (Real.log y/V-v))) =
      ∫⁻ y in Set.Ioc l r, ENNReal.ofReal (1/V) * rate (a::x) (Real.log y/V) := by
  have m : Measurable (Function.uncurry (fun v y : ℝ =>
      ENNReal.ofReal (1/V) * (ENNReal.ofReal (1/v) * rate x (Real.log y/V-v)))) := by
    apply Measurable.mul measurable_const
    apply Measurable.mul
    · fun_prop
    · exact (rateMeasurable x).comp
        (((Real.measurable_log.comp measurable_snd).div measurable_const).sub measurable_fst)
  rw [lintegral_lintegral_swap m.aemeasurable]
  apply setLIntegral_congr_fun measurableSet_Ioc
  intro y _
  dsimp only
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,firstFactor a h]

theorem productIdentity {V : ℝ} (vp : 0 < V) (x : List ℕ) {l : ℝ}
    (lp : 0 < l) (r : ℝ) :
    productMass V x l r = ∫⁻ y in Set.Ioc l r,
      ENNReal.ofReal (1/V) * rate x (Real.log y/V) := by
  induction x generalizing l r with
  | nil => simp [productMass,rate]
  | cons a x ih =>
    cases x with
    | nil => exact oneProduct vp a lp r
    | cons b x =>
      rw [productMass,logMeasure vp]
      refine Eq.trans ?_ (swapped (a := a) (x := b::x) (by simp))
      apply setLIntegral_congr_fun (show MeasurableSet (exponentBin a) from measurableSet_Ico)
      intro v _
      dsimp only
      rw [ih (div_pos lp (Real.exp_pos _))]
      exact converted vp lp r v (b::x)

#print axioms productIdentity
end Gap287.G41.Reverse
