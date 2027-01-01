import G41LogMonotone
import G41Quadrature

/-! Successive replacement in a labelled product, with repetitions
allowed. The remaining continuous average stays monotone in the partial sum. -/
noncomputable section
namespace Gap287.G41.LogSwap
open Finset Real MeasureTheory
set_option maxHeartbeats 3200000

variable {V ε z w s t : ℝ} {i : ℕ} {y : List ℕ} {f : ℝ → ℝ}

private lemma shrink (z w : ℝ) (y : List ℕ)
    (hs : s ∈ Set.Icc (i:ℝ) (i+1)) (ht : t ∈ Set.Icc (i:ℝ) (i+1)) :
    Set.Icc (z+s+y.sum) (w+t+y.sum+y.length) ⊆
      Set.Icc (z+(i::y).sum) (w+(i::y).sum+(i::y).length) := by
  intro x hx
  simp only [Set.mem_Icc,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
  exact ⟨by linarith only [hs.1,hx.1],by linarith only [ht.2,hx.2]⟩

private lemma runFit (fc : Continuous f) (y : List ℕ) (z a b : ℝ) :
    IntervalIntegrable (fun x => Price.run y f (z+x) / max x 1) volume a b := by
  apply Continuous.intervalIntegrable
  have h := Price.runContinuous y fc
  fun_prop (disch := intro x; exact (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).ne')

private lemma increasing (fc : Continuous f) (zw : z ≤ w)
    (fm : MonotoneOn f (Set.Icc (z+y.sum) (w+y.sum+y.length))) :
    Price.run y f z ≤ Price.run y f w := by
  induction y generalizing z w with
  | nil =>
    apply fm _ _ zw <;> simp [zw]
  | cons i y ih =>
    rw [Price.run,Price.run]
    apply intervalIntegral.integral_mono_on (by linarith) (runFit fc _ _ _ _) (runFit fc _ _ _ _)
    intro t ht
    apply div_le_div_of_nonneg_right _ (zero_le_one.trans (le_max_right _ _))
    exact ih (add_le_add zw le_rfl) (fm.mono (shrink z w y ht ht))

private lemma bounded (u : ∀ x ∈ Set.Icc (z+y.sum) (z+y.sum+y.length), |f x| ≤ 2) :
    |Price.run y f z| ≤ 2 := by
  induction y generalizing z with
  | nil => exact u z (by simp)
  | cons i y ih =>
    rw [Price.run,← Real.norm_eq_abs]
    apply le_trans (b := (2:ℝ) * |(i:ℝ)+1-i|) _ (by simp)
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [Set.uIoc_of_le (by linarith : (i:ℝ) ≤ i+1)] at ht
    have ht' : t ∈ Set.Icc (i:ℝ) (i+1) := ⟨ht.1.le,ht.2⟩
    have m := le_max_right t (1:ℝ)
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (zero_lt_one.trans_le m)]
    exact (div_le_self (abs_nonneg _) m).trans
      (ih (z := z+t) fun x hx => u x (shrink z z y ht' ht' hx))

theorem product (vp : 0 < V) (src : Input V ε) (ep : 0 ≤ ε) (small : ε ≤ 1/100)
    (valid : ∀ i ∈ y, 80 ≤ i ∧ i < 340) (fc : Continuous f)
    (fm : MonotoneOn f (Set.Icc (z+y.sum) (z+y.sum+y.length)))
    (u : ∀ x ∈ Set.Icc (z+y.sum) (z+y.sum+y.length), |f x| ≤ 2) :
    |value V y f z - Price.run y f z| ≤ 6*(y.length:ℝ)*ε := by
  induction y generalizing z with
  | nil => simp [lists,value,Price.run]
  | cons i y ih =>
    obtain ⟨lo,hi⟩ := valid i (.head _)
    have vy : ∀ j ∈ y, 80 ≤ j ∧ j < 340 := fun j hj => valid j (.tail _ hj)
    let F := fun t => value V y f (z+t)
    let G := fun t => Price.run y f (z+t)
    have comp (t) (ht : t ∈ Set.Icc (i:ℝ) (i+1)) :
        |F t - G t| ≤ 6*(y.length:ℝ)*ε :=
      ih (z := z+t) vy (fm.mono (shrink z z y ht ht))
        (fun x hx => u x (shrink z z y ht ht hx))
    have cont : Continuous G := (Price.runContinuous y fc).comp (continuous_const.add continuous_id)
    have mono : MonotoneOn G (Set.Icc (i:ℝ) (i+1)) := by
      intro s hs t ht le
      exact increasing fc (add_le_add le_rfl le) (fm.mono (shrink z z y hs ht))
    have cap (t) (ht : t ∈ Set.Icc (i:ℝ) (i+1)) : |G t| ≤ 2 :=
      bounded (y := y) (z := z+t) (fun x hx => u x (shrink z z y ht ht hx))
    rw [valueCons,Price.runStep (by omega : 0 < i)]
    change |sample V i F - area i G| ≤ _
    apply le_trans (abs_sub_le _ (sample V i G) _)
    apply le_trans (add_le_add (sampleError vp src small lo hi (by positivity) comp)
      (monotoneTest vp src ep small lo hi cont mono cap))
    rw [List.length_cons,Nat.cast_add,Nat.cast_one]
    exact le_of_eq (by ring)

#print axioms product
end Gap287.G41.LogSwap
