import G41DensityBound

/-! Slice integration in original logarithmic exponents, before the
affine substitution to bin coordinates. Each density uses dα/α. -/
open MeasureTheory
open scoped ENNReal
namespace Gap287.G41.Reverse
set_option maxHeartbeats 5000000

noncomputable def exponentBin (a : ℕ) : Set ℝ := Set.Ico ((a:ℝ)/68) ((a+1:ℝ)/68)
noncomputable def factor (a : ℕ) : ℝ → ℝ≥0∞ :=
  (exponentBin a).indicator (fun v => ENNReal.ofReal (1/v))

/-- The last coordinate is fixed. Each preceding coordinate is integrated
with respect to Lebesgue measure, with the restricted reciprocal density. -/
noncomputable def rate : List ℕ → ℝ → ℝ≥0∞
  | [], _ => 0
  | [a], t => factor a t
  | a::b::x, t => ∫⁻ v, factor a v * rate (b::x) (t-v)

private lemma stretch (a : ℕ) {F : ℝ → ℝ≥0∞} (m : Measurable F) :
    (∫⁻ u, F u) = 68 * ∫⁻ v, F (68*v-a) := by
  calc
    _ = ∫⁻ s, F (s-a) := (lintegral_sub_right_eq_self F (a:ℝ)).symm
    _ = ∫⁻ s, F (s-a) ∂(ENNReal.ofReal |(68:ℝ)| • Measure.map ((68:ℝ) * ·) volume) := by
        rw [Real.smul_map_volume_mul_left (by norm_num)]
    _ = _ := by
        have h : Measurable (fun s : ℝ => F (s-a)) := m.comp (measurable_id.sub measurable_const)
        rw [lintegral_smul_measure,lintegral_map h (measurable_const_mul _)]
        norm_num [smul_eq_mul]

theorem factorWindow (a : ℕ) (v : ℝ) : factor a v = 68 * window a (68*v-a) := by
  have e : v ∈ exponentBin a ↔ 68*v-a ∈ Set.Ico (0:ℝ) 1 := by
    simp only [exponentBin,Set.mem_Ico]
    constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
  by_cases h : v ∈ exponentBin a
  · have eq : 1/v = 68 * weight a (68*v-a) := by
      rw [weight,show a+(68*v-a) = 68*v by ring]
      by_cases k : v = 0
      · simp [k]
      field_simp
    rw [factor,window,Set.indicator_of_mem h,Set.indicator_of_mem (e.mp h),eq,
      ENNReal.ofReal_mul (by norm_num)]
    norm_num
  · rw [factor,window,Set.indicator_of_notMem h,Set.indicator_of_notMem (mt e.mpr h),mul_zero]

/-- The factor 68 is the density conversion for the total. -/
theorem changeBins (x : List ℕ) (t : ℝ) :
    rate x t = 68 * logDensity x (68*t-x.sum) := by
  induction x generalizing t with
  | nil => simp [rate,logDensity]
  | cons a x ih =>
    cases x with
    | nil => simpa only [rate,logDensity,List.sum_singleton] using factorWindow a t
    | cons b x =>
      let s : ℝ := 68*t-((a::b::x).sum:ℝ)
      let F := fun u : ℝ => window a u * logDensity (b::x) (-u+s)
      have m : Measurable F := (windowMeasurable a).mul
        ((logMeasurable (b::x)).comp (measurable_id.neg.add measurable_const))
      have h : logDensity (a::b::x) s = ∫⁻ u, F u := by rw [logDensity,lconvolution_def]
      rw [rate,h,stretch a m,← lintegral_const_mul' _ _ (by norm_num),
        ← lintegral_const_mul' _ _ (by norm_num)]
      apply lintegral_congr_ae
      apply ae_of_all
      intro v
      dsimp only [F]
      rw [factorWindow,ih]
      have r : -(68*v-a)+s = 68*(t-v)-((b::x).sum:ℝ) := by
        unfold s
        rw [List.sum_cons,Nat.cast_add]
        ring
      rw [r]
      ring

theorem ratePerm {x y : List ℕ} (p : x.Perm y) (t : ℝ) :
    rate x t = rate y t := by
  rw [changeBins,changeBins,logPerm p,p.sum_eq]

theorem rateMeasurable (x : List ℕ) : Measurable (rate x) := by
  simp_rw [funext (changeBins x)]
  exact measurable_const.mul ((logMeasurable x).comp
    ((measurable_const.mul measurable_id).sub measurable_const))

#print axioms factorWindow
#print axioms changeBins
#print axioms ratePerm
#print axioms rateMeasurable
end Gap287.G41.Reverse
