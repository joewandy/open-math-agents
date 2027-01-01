import G41Corner
import G41Convolution

/-! Transfer the pointwise symmetric bound to a single labelled
profile integral, with the density variable already in bin units. -/
open MeasureTheory
open scoped ENNReal
namespace Gap287.G41.Reverse
set_option maxHeartbeats 5000000

private noncomputable def summandAt (z : ℕ × List ℕ) : List ℝ → ℝ≥0∞
  | [] => 0
  | t::u => ENNReal.ofReal (weight z.1 t) * ENNReal.ofReal (assign z.2 u)

private lemma splitAssignment (x : List ℕ) {u : List ℝ}
    (c : cube u) (l : u ≠ []) :
    ((takeOut x).map fun z => summandAt z u).sum = ENNReal.ofReal (assign x u) := by
  cases u with
  | nil => exact (l rfl).elim
  | cons t u =>
    obtain ⟨e,k⟩ := cubeCons.mp c
    rw [assign,pick]
    generalize takeOut x = zs
    let f := fun z : ℕ × List ℕ => weight z.1 t * assign z.2 u
    have a (y : List (ℕ × List ℕ)) : 0 ≤ (y.map f).sum := by
      induction y with
      | nil => exact le_rfl
      | cons z zs ih =>
        rw [List.map_cons,List.sum_cons]
        exact add_nonneg (mul_nonneg (weightNonnegative _ e.1) (assignNonnegative _ k)) ih
    induction zs with
    | nil => simp
    | cons z zs ih =>
      rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,summandAt,ih,
        ENNReal.ofReal_add (mul_nonneg (weightNonnegative _ e.1) (assignNonnegative _ k)) (a zs),
        ENNReal.ofReal_mul (weightNonnegative _ e.1)]

/-- Integrate the sum over all choices of first label. Each contributes
at least the same factorial multiple of the unaveraged integral. -/
theorem symLower (n : ℕ) {x : List ℕ} (h : x.length = n+1) (s : ℝ) :
    x.length.factorial * logDensity x s ≤
      fiber n s (fun u => ENNReal.ofReal (assign x u)) := by
  induction n generalizing x s with
  | zero =>
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp h
    simp [logDensity,window,Set.indicator,fiber,assign,pickCons,pickNil]
  | succ n ih =>
    let a : ℝ≥0∞ := (n+1).factorial * logDensity x s
    have each (z : ℕ × List ℕ) (m : z ∈ takeOut x) : a ≤ fiber (n+1) s (summandAt z) := by
      have p := extraction m
      have l := p.length_eq
      rw [List.length_cons,h] at l
      have j : z.2.length = n+1 := by omega
      have r : z.2 ≠ [] := by intro e; rw [e] at j; simp at j
      unfold a
      rw [← logPerm p,logStep z.1 r,fiber,← lintegral_const_mul' _ _ (by simp)]
      apply setLIntegral_mono' measurableSet_Ico
      intro t _
      simp only [summandAt]
      rw [fiberScale _ _ _ ENNReal.ofReal_ne_top,mul_left_comm]
      have k := ih j (s-t)
      rw [j] at k
      exact mul_le_mul_right k _
    have z := fiberSum (n+1) s (takeOut x) summandAt a each
    rw [extractionSize,h] at z
    rw [h,Nat.factorial_succ,Nat.cast_mul,mul_assoc]
    refine z.trans (fiberMono _ _ _ _ ?_)
    intro u c l _
    exact (splitAssignment _ c (by rintro rfl; simp at l)).le

/-- Actual unsymmetrized integral against the product of reciprocals.
The extended-real upper bound also certifies finiteness. -/
theorem densityBound {x : List ℕ} (g : good x) {j : ℕ} (a : j < x.length)
    {δ : ℝ} (lo : 0 ≤ δ) (hi : δ < 1) :
    logDensity x (j+δ) ≤
      ENNReal.ofReal (vertex x j * slice (x.length-1) (j+δ)) := by
  have l : x.length = x.length-1+1 := by omega
  have p : 0 ≤ vertex x j := by unfold vertex; positivity
  have z := (symLower _ l (j+δ)).trans
    (fiberLimit _ _ ((x.length.factorial : ℝ) * vertex x j) _ fun _ c eq h =>
      ENNReal.ofReal_le_ofReal (vertexBound g c lo hi h (eq.trans l.symm) a.le))
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,mul_assoc,
    ← ENNReal.ofReal_mul p] at z
  have h₀ : (x.length.factorial:ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos x.length).ne'
  exact (ENNReal.mul_le_mul_iff_right h₀ (by simp)).mp z

#print axioms symLower
#print axioms densityBound
end Gap287.G41.Reverse
