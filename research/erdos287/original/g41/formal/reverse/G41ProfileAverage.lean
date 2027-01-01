import G41Continuous
import G41Binding

/-! Real-valued form and physical interval average. Finiteness is
proved before using the real form of the nonnegative integral. -/
open MeasureTheory
open scoped ENNReal
namespace Gap287.G41.Reverse
set_option maxHeartbeats 6000000

noncomputable def ν (t : ℝ) : ℝ := (nu Cells.table t).toReal

open scoped Classical in
theorem signedIntegrand (u : List ℝ) :
    integrand Cells.table u = if rough u then
      ENNReal.ofReal ((Cells.correction (labels u) : ℝ)/(100000000*u.length.factorial)) *
        inverses u else 0 := by
  have h : (loss Cells.table (labels u) : ℝ) = Cells.correction (labels u) := by
    exact_mod_cast signedLoss (labels u)
  rw [integrand,orderedFactor,h,labelsLength]

theorem nuMeasurable (T : Book) : Measurable (nu T) := by
  classical
  have p (x : List ℕ) :
      Measurable (fun t => if canonical x then piece T t x else 0) := by
    by_cases h : canonical x
    · simp only [if_pos h,piece]
      exact measurable_const.mul (rateMeasurable _)
    · simp only [if_neg h]
      exact measurable_const
  unfold nu
  simp_rw [ENNReal.tsum_eq_iSup_sum]
  exact .iSup fun s => s.measurable_fun_sum fun i _ => p i

theorem measurablePrice : Measurable ν :=
  (nuMeasurable Cells.table).ennreal_toReal

theorem actualIntegral (h : (profiles.map (accounted Cells.table)).sum = stated)
    {t : ℝ} (lo : 1 ≤ t) (hi : t ≤ 1+0.0000000001) :
    ENNReal.ofReal (ν t) = continuousNu Cells.table t ∧
    0 ≤ ν t ∧ ν t < 0.035254 := by
  have k := reversedBound h lo hi
  have n := (k.trans_le le_top).ne
  rw [ν,continuousFormula Cells.table lo hi]
  refine ⟨ENNReal.ofReal_toReal n,ENNReal.toReal_nonneg,?_⟩
  have p := (ENNReal.toReal_lt_toReal n ENNReal.ofReal_ne_top).mpr k
  rwa [ENNReal.toReal_ofReal (by norm_num)] at p

noncomputable def perUnit (V y : ℝ) := ν (Real.log y / V) / V

noncomputable def average (V a b : ℝ) :=
  V / (b-a) * ∫ y in a..b, perUnit V y

theorem averageBound (h : (profiles.map (accounted Cells.table)).sum = stated)
    {V a b : ℝ} (vp : 0 < V) (ap : 0 < a) (ab : a < b)
    (lo : V ≤ Real.log a) (hi : Real.log b ≤ (1+0.0000000001)*V) :
    IntervalIntegrable (perUnit V) volume a b ∧
    (∫ y in a..b, perUnit V y) ≤ (b-a)*0.035254/V ∧
    average V a b ≤ 0.035254 := by
  let K : ℝ := 0.035254 / V
  have p (y : ℝ) (hy : y ∈ Set.Icc a b) :
      0 ≤ perUnit V y ∧ perUnit V y ≤ K := by
    have a₁ := Real.log_le_log ap hy.1
    have a₂ := Real.log_le_log (ap.trans_le hy.1) hy.2
    have u := (actualIntegral h (t := Real.log y / V)
      ((le_div_iff₀ vp).mpr (by linarith)) ((div_le_iff₀ vp).mpr (a₂.trans hi))).2
    exact ⟨div_nonneg u.1 vp.le,div_le_div_of_nonneg_right u.2.le vp.le⟩
  have m : Measurable (perUnit V) :=
    (measurablePrice.comp (Real.measurable_log.div measurable_const)).div measurable_const
  have i : IntervalIntegrable (perUnit V) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ab.le]
    have k : IntegrableOn (fun _ : ℝ => K) (Set.Ioc a b) :=
      integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    apply Integrable.mono' k m.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    obtain ⟨u,v⟩ := p y ⟨hy.1.le,hy.2⟩
    rwa [Real.norm_eq_abs,abs_of_nonneg u]
  have z := intervalIntegral.integral_mono_on ab.le i (intervalIntegrable_const (c := K))
    (fun y hy => (p y hy).2)
  rw [intervalIntegral.integral_const,smul_eq_mul] at z
  refine ⟨i,z.trans_eq (by unfold K; ring),?_⟩
  unfold average
  have d : 0 < b-a := sub_pos.mpr ab
  refine (mul_le_mul_of_nonneg_left z (div_nonneg vp.le d.le)).trans_eq ?_
  unfold K
  field_simp

#print axioms signedIntegrand
#print axioms nuMeasurable
#print axioms measurablePrice
#print axioms actualIntegral
#print axioms averageBound
end Gap287.G41.Reverse
