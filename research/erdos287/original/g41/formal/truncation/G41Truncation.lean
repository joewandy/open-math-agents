import G41ProductCut
import G41Repeats

/-! Remove the global log cuts and the squarefree restriction at once.
The upper bound removes all restrictions. The lower bound charges the
union of failure events against the appropriate product masses. -/
noncomputable section
namespace Gap287.G41.Truncation
open Finset Real
open scoped Classical
set_option maxHeartbeats 1900000

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {s t : ι → Finset ℕ} {w g : ι → ℕ → ℝ} {k R Z : ℕ}
  {V h : ℝ} {O L A : Finset ι} {μ σ₂ : ι → ℝ}

theorem upper (nn : ∀ i, ∀ m ∈ s i, 0 ≤ w i m) (V : ℝ) (L A : Finset ι) :
    retained s w V L A ≤ total s w := by
  rw [← cartesian]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ hx _ => nonneg nn hx)

theorem losses (nn : ∀ i, ∀ m ∈ s i, 0 ≤ w i m) (V : ℝ) (L A : Finset ι) :
    total s w ≤ retained s w V L A + cutLoss s w V L A + repeatLoss s w := by
  rw [← cartesian,retained,kept,sum_filter,cutLoss,repeatLoss,← sum_add_distrib,
    ← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  have p := nonneg nn hx
  by_cases a : Squarefree (∏ i, x i) <;>
    by_cases b : fits V L x ∧ fits V A x <;> simp only [a,b,true_and,false_and,if_true,if_false] <;>
    linarith

/-- Exact number of positions. The enlarged reference is only used for
repeated primes and may restore a long slot's excluded initial segment. -/
theorem compare (sup : Support s w R Z) (maj : Majorant s t w g)
    (mom : Moments s w O k V h μ σ₂) (left : Cut s V O L) (right : Cut s V O A) :
    total s w - total s w / 10^9 - (Fintype.card ι:ℝ)^2 / Z * total t g ≤
      retained s w V L A ∧ retained s w V L A ≤ total s w := by
  refine ⟨?_,upper sup.nn V L A⟩
  linarith only [losses sup.nn V L A,cutBound sup mom left right,repeatBound sup maj]

/-- Bound in terms of the number of primary labels. -/
theorem truncate (sup : Support s w R Z) (maj : Majorant s t w g)
    (mom : Moments s w O k V h μ σ₂) (left : Cut s V O L) (right : Cut s V O A)
    (count : Fintype.card ι ≤ k+2) :
    total s w - total s w / 10^9 - ((k:ℝ)+2)^2 / Z * total t g ≤
      retained s w V L A ∧ retained s w V L A ≤ total s w := by
  obtain ⟨lo,hi⟩ := compare sup maj mom left right
  have card : (Fintype.card ι:ℝ) ≤ (k:ℝ)+2 := by exact_mod_cast count
  refine ⟨le_trans (sub_le_sub_left ?_ _) lo,hi⟩
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) card 2) (Nat.cast_nonneg _))
    (totalNonneg maj.nn)

omit [Fintype ι] [DecidableEq ι] in
/-- If no long lower threshold intervenes, the same support and weights
can be used on both sides of the divisor comparison. -/
theorem same (nn : ∀ i, ∀ m ∈ s i, 0 ≤ w i m)
    (div : ∀ i (d m : ℕ), 0 < d → d*m ∈ s i → m ∈ s i ∧ (d:ℝ)*w i (d*m) ≤ w i m) :
    Majorant s s w w :=
  ⟨fun _ => Subset.rfl,fun _ _ _ => le_rfl,nn,div⟩

#print axioms upper
#print axioms losses
#print axioms compare
#print axioms truncate
#print axioms same
end Gap287.G41.Truncation
