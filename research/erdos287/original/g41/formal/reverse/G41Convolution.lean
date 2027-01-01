import G41Integral
import Mathlib.Analysis.LConvolution
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The unaveraged density of a labelled profile at a fixed sum.
Permutation invariance follows from commutativity and associativity of
nonnegative convolution, including when the last coordinate moves. -/
open MeasureTheory
open scoped ENNReal
namespace Gap287.G41.Reverse
set_option maxHeartbeats 5000000

noncomputable def window (a : ℕ) : ℝ → ℝ≥0∞ :=
  (Set.Ico (0:ℝ) 1).indicator (fun u => ENNReal.ofReal (weight a u))

noncomputable def logDensity : List ℕ → ℝ → ℝ≥0∞
  | [] => 0
  | [a] => window a
  | a::b::x => window a ⋆ₗ logDensity (b::x)

theorem windowMeasurable (a : ℕ) : Measurable (window a) := by
  unfold window weight
  apply Measurable.indicator _ measurableSet_Ico
  fun_prop

theorem logCons (a : ℕ) {x : List ℕ} (h : x ≠ []) :
    logDensity (a::x) = window a ⋆ₗ logDensity x := by
  cases x with
  | nil => exact (h rfl).elim
  | cons => rw [logDensity]

theorem logMeasurable (x : List ℕ) : Measurable (logDensity x) := by
  induction x with
  | nil => rw [logDensity]; exact measurable_const
  | cons a x ih =>
    by_cases h : x = []
    · subst x
      rw [logDensity]
      exact windowMeasurable a
    rw [logCons a h]
    exact measurable_lconvolution volume (windowMeasurable a) ih

theorem logPerm {x y : List ℕ} (h : x.Perm y) : logDensity x = logDensity y := by
  induction h with
  | nil => rfl
  | @cons a x y p ih =>
    by_cases e : x = []
    · subst x
      have h : y = [] := by simpa using p.symm
      subst y
      rfl
    have hy : y ≠ [] := by
      intro z
      subst y
      exact e (by simpa using p)
    rw [logCons a e,logCons a hy,ih]
  | swap a b x =>
    by_cases e : x = []
    · subst x
      rw [logDensity,logDensity,logDensity,logDensity,lconvolution_comm]
    rw [logCons b (x := a::x) (by simp),logCons a (x := b::x) (by simp),logCons a e,logCons b e,
      lconvolution_assoc (windowMeasurable b) (windowMeasurable a) (logMeasurable x),
      lconvolution_assoc (windowMeasurable a) (windowMeasurable b) (logMeasurable x)]
    rw [lconvolution_comm (f := window b) (g := window a)]
  | trans _ _ ih jh => exact ih.trans jh

/-- One labelled density factor in the coordinates u = 68α - a.
There is no normalization by mass in this integral. -/
theorem logStep (a : ℕ) {x : List ℕ} (h : x ≠ []) (s : ℝ) :
    logDensity (a::x) s = ∫⁻ t in Set.Ico (0:ℝ) 1,
      ENNReal.ofReal (weight a t) * logDensity x (s-t) := by
  rw [logCons a h,lconvolution_def,← lintegral_indicator measurableSet_Ico]
  apply lintegral_congr_ae
  apply ae_of_all
  intro t
  dsimp only
  by_cases e : t ∈ Set.Ico (0:ℝ) 1
  · rw [window,Set.indicator_of_mem e,Set.indicator_of_mem e,neg_add_eq_sub]
  · rw [window,Set.indicator_of_notMem e,Set.indicator_of_notMem e,zero_mul]

/-- Product along a single ordering of the labels. -/
noncomputable def rawProduct : List ℕ → List ℝ → ℝ≥0∞
  | [], _ => 1
  | _::_, [] => 0
  | a::x, t::u => ENNReal.ofReal (weight a t) * rawProduct x u

theorem unaveraged (n : ℕ) {x : List ℕ} (h : x.length = n+1) (s : ℝ) :
    logDensity x s = fiber n s (rawProduct x) := by
  induction n generalizing x s with
  | zero =>
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp h
    rw [logDensity,window,fiber]
    simp only [Set.indicator,Set.mem_Ico,rawProduct,mul_one]
  | succ n ih =>
    cases x with
    | nil => simp at h
    | cons a x =>
      rw [List.length_cons] at h
      have l : x.length = n+1 := by omega
      rw [logStep a (by rintro rfl; simp at l),fiber]
      apply setLIntegral_congr_fun measurableSet_Ico
      intro t _
      dsimp only
      rw [ih l,← fiberScale _ _ _ ENNReal.ofReal_ne_top]
      rfl

#print axioms windowMeasurable
#print axioms logCons
#print axioms logMeasurable
#print axioms logPerm
#print axioms logStep
#print axioms unaveraged
end Gap287.G41.Reverse
