import G41Product
import G41ProfileAverage

/-! From the sum of unrestricted continuous products, with the actual
corrections and factorials, to the normalized interval rate. -/
open MeasureTheory
open scoped ENNReal
namespace Gap287.G41.Reverse
set_option maxHeartbeats 6000000

noncomputable def productWeight (x : List ℕ) :=
  ENNReal.ofReal ((loss Cells.table x:ℝ)/(100000000 * repetition x))

noncomputable def productCorrection (V l r : ℝ) :=
  ∑ x ∈ profiles.toFinset, productWeight x * productMass V x l r

theorem onlyNegative (V l r : ℝ) :
    productCorrection V l r =
    ∑ x ∈ profiles.toFinset with Cells.score x < 0,
      ENNReal.ofReal ((Cells.correction x:ℝ)/(100000000 * repetition x)) *
        productMass V x l r := by
  rw [productCorrection,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  have e : (loss Cells.table x:ℝ) = Cells.correction x := by exact_mod_cast signedLoss x
  rw [productWeight,e]
  split
  · rfl
  · rename_i h
    have z : Cells.correction x = 0 := by rw [Cells.correction]; omega
    simp [z]

private lemma weightedDensity {V l : ℝ} (vp : 0 < V) (lp : 0 < l)
    (r : ℝ) (I : Finset (List ℕ)) :
    (∑ x ∈ I, productWeight x * productMass V x l r) =
    ∫⁻ y in Set.Ioc l r, ENNReal.ofReal (1/V) *
      ∑ x ∈ I, piece Cells.table (Real.log y/V) x := by
  let F := fun x y => ENNReal.ofReal (1/V) * piece Cells.table (Real.log y/V) x
  have m (x : List ℕ) : Measurable (F x) :=
    measurable_const.mul (measurable_const.mul ((rateMeasurable x).comp
      (Real.measurable_log.div measurable_const)))
  simp_rw [Finset.mul_sum]
  rw [lintegral_finsetSum I (f := F) (fun i _ => m i)]
  apply Finset.sum_congr rfl
  intro x _
  rw [productWeight,productIdentity vp x lp,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_congr_fun measurableSet_Ioc
  intro y _
  dsimp only [F,piece]
  exact mul_left_comm _ _ _

theorem massIdentity (h : (profiles.map (accounted Cells.table)).sum = stated)
    {V l r : ℝ} (vp : 0 < V) (lp : 0 < l) (lr : l < r)
    (lo : V ≤ Real.log l) (hi : Real.log r ≤ (1+0.0000000001)*V) :
    productCorrection V l r = ENNReal.ofReal (∫ y in l..r, perUnit V y) := by
  have i := (averageBound h vp lp lr lo hi).1
  have p (y : ℝ) : 0 ≤ perUnit V y := div_nonneg ENNReal.toReal_nonneg vp.le
  rw [productCorrection,weightedDensity vp lp,intervalIntegral.integral_of_le lr.le,
    ofReal_integral_eq_lintegral_ofReal i.1 (ae_of_all _ p)]
  apply setLIntegral_congr_fun measurableSet_Ioc
  intro y hy
  have a : 1 ≤ Real.log y / V :=
    (le_div_iff₀ vp).mpr (by rw [one_mul]; exact lo.trans (Real.log_le_log lp hy.1.le))
  have b : Real.log y / V ≤ 1+0.0000000001 :=
    (div_le_iff₀ vp).mpr ((Real.log_le_log (lp.trans hy.1) hy.2).trans hi)
  dsimp only
  have e := (actualIntegral h a b).1
  rw [continuousFormula _ a b] at e
  rw [List.sum_toFinset _ uniqueProfiles,← fullNu Cells.table a b,← e,
    ← ENNReal.ofReal_mul (by positivity),perUnit,one_div,inv_mul_eq_div]

theorem massPrice (h : (profiles.map (accounted Cells.table)).sum = stated)
    {V l r : ℝ} (vp : 0 < V) (lp : 0 < l) (lr : l < r)
    (lo : V ≤ Real.log l) (hi : Real.log r ≤ (1+0.0000000001)*V) :
    productCorrection V l r ≤ ENNReal.ofReal ((r-l)*0.035254/V) ∧
    V/(r-l)*(productCorrection V l r).toReal = average V l r := by
  rw [massIdentity h vp lp lr lo hi]
  have nz : 0 ≤ ∫ y in l..r, perUnit V y :=
    intervalIntegral.integral_nonneg lr.le fun _ _ => div_nonneg ENNReal.toReal_nonneg vp.le
  exact ⟨ENNReal.ofReal_le_ofReal (averageBound h vp lp lr lo hi).2.1,
    by rw [ENNReal.toReal_ofReal nz]; rfl⟩

#print axioms onlyNegative
#print axioms massIdentity
#print axioms massPrice
end Gap287.G41.Reverse
