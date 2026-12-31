import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

namespace Gap287.G36
open Finset

/-- The eight groups have finite sets of hit labels at each sample point. -/
abbrev Hits := ℕ → Fin 8 → Finset ℕ
abbrev Scores := ℕ → Fin 8 → ℕ → ℝ

noncomputable def total (A : Hits) (F : Scores) (n : ℕ) : ℝ :=
  ∑ g : Fin 8, ∑ i ∈ A n g, F n g i

noncomputable def diagonal (A : Hits) (F : Scores) (n : ℕ) : ℝ :=
  ∑ g : Fin 8, ∑ i ∈ A n g, (F n g i)^2

/-- Each ordered pair of distinct hits in the same group contributes the
    square of the score at its first label. -/
noncomputable def upper (A : Hits) (F : Scores) (n : ℕ) : ℝ :=
  ∑ g : Fin 8, ∑ i ∈ A n g, ∑ _j ∈ (A n g).erase i, (F n g i)^2

/-- The three bounds use one positive normalization W. Both scores may
    have either sign. The same H n is used across all groups and labels at n. -/
structure Moments (X : Finset ℕ) (A : Hits) (F : Scores) (H : ℕ → ℝ) (W : ℝ) : Prop where
  positive : 0 < W
  lower : 2.62 * W ≤ ∑ n ∈ X, (2 * total A F n * H n - (H n)^2)
  diag : ∑ n ∈ X, diagonal A F n ≤ 1.214 * W
  off : ∑ n ∈ X, upper A F n ≤ 1.392 * W

/-- Sum the inequality 2*f i*f j ≤ (f i)² + (f j)² over the full square
    of one set of hits, then remove the diagonal exactly once. -/
theorem groupBound (t : Finset ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ t, f i)^2 ≤ (∑ i ∈ t, (f i)^2) +
      ∑ i ∈ t, ∑ _j ∈ t.erase i, (f i)^2 := by
  have pair :
      (∑ i ∈ t, ∑ j ∈ t, 2 * f i * f j) ≤
        ∑ i ∈ t, ∑ j ∈ t, ((f i)^2 + (f j)^2) :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => by linarith only [sq_nonneg (f i - f j)]
  have swap : (∑ _i ∈ t, ∑ j ∈ t, (f j)^2) = ∑ i ∈ t, ∑ _j ∈ t, (f i)^2 := sum_comm
  have split : (∑ i ∈ t, ∑ _j ∈ t, (f i)^2) =
      (∑ i ∈ t, (f i)^2) + ∑ i ∈ t, ∑ _j ∈ t.erase i, (f i)^2 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i hi => (add_sum_erase t (fun _ => (f i)^2) hi).symm
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul] at pair
  rw [swap, split] at pair
  linarith only [pair]

variable {X : Finset ℕ} {A : Hits} {F : Scores} {H : ℕ → ℝ}

theorem singleGroup (n : ℕ) (alone : ∀ g h : Fin 8, g < h →
    (A n g).Nonempty → ¬ (A n h).Nonempty) :
    (total A F n)^2 ≤ diagonal A F n + upper A F n := by
  unfold total diagonal upper
  by_cases hit : ∃ g, (A n g).Nonempty
  · obtain ⟨g,hg⟩ := hit
    have empty (h : Fin 8) (ne : h ≠ g) : A n h = ∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mp
      intro hh
      rcases lt_or_gt_of_ne ne with lt | gt
      · exact alone h g lt hh hg
      · exact alone g h gt hg hh
    rw [sum_eq_single_of_mem g (mem_univ _) (fun h _ ne => by simp [empty h ne]),
        sum_eq_single_of_mem g (mem_univ _) (fun h _ ne => by simp [empty h ne]),
        sum_eq_single_of_mem g (mem_univ _) (fun h _ ne => by simp [empty h ne])]
    exact groupBound (A n g) (F n g)
  · have empty (g : Fin 8) : A n g = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp (fun hg => hit ⟨g,hg⟩)
    simp [empty]

/-- A single sample point has hits in two different groups. If there
    were no such point, the lower sum would be at most 2.606 * W. -/
theorem twoGroups {W : ℝ} (m : Moments X A F H W) :
    ∃ n ∈ X, ∃ g h : Fin 8, g < h ∧ (A n g).Nonempty ∧ (A n h).Nonempty := by
  by_contra no
  have bound : (∑ n ∈ X, (2 * total A F n * H n - (H n)^2)) ≤
      (∑ n ∈ X, diagonal A F n) + ∑ n ∈ X, upper A F n := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro n hn
    apply le_trans _ (singleGroup (A := A) (F := F) n
      (fun g h lt hg hh => no ⟨n,hn,g,h,lt,hg,hh⟩))
    linarith only [sq_nonneg (total A F n - H n)]
  linarith only [m.positive,m.lower,m.diag,m.off,bound]

#print axioms groupBound
#print axioms singleGroup
#print axioms twoGroups
end Gap287.G36
