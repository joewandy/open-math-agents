import G40Refill
import G40Rows
import Mathlib.Algebra.Order.Archimedean.Real.Basic

open Finset
namespace Gap287.G40
set_option maxHeartbeats 2000000

abbrev ordinary (m N : ℕ) (T : Finset ℕ) := Icc m N \ T

def Exact (m N : ℕ) (T Y : Finset ℕ) : Prop :=
  ∃ X, Word m N X ∧ X ∩ T = Y ∧ mass X = 1

/-- The two older estimates are inputs. The preparation supplies an
    uncorrected word plus its pools, with their original separate budgets. -/
def Preparation (m N P : ℕ) (T Y : Finset ℕ) (L : ℝ) : Prop :=
  ∀ X, Word m N X → X ∩ T = Y → grid P X →
    ∃ a : Prepared m N P T Y, (a.exceptions.card : ℝ) < 201 * N / L^14 ∧
      ((a.S.biUnion a.V).card : ℝ) ≤ N / L^11

/-- This is the G9 lift, expressed via actual bracketing words. The lower
    and upper words only need to have the prescribed pattern. -/
def Lift (m N P : ℕ) (T Y : Finset ℕ) (L : ℝ) : Prop :=
  ∀ X, Word m N X → X ∩ T = Y → grid P X →
    (∃ A, Word m N A ∧ A ∩ T = Y ∧ mass A ≤ 1 - 5000 / L^11) →
    (∃ C, Word m N C ∧ C ∩ T = Y ∧ 1 + 5000 / L^11 ≤ mass C) →
    Exact m N T Y

/-- The lower mass estimate is made separately from the lift. -/
def Lower (m N P : ℕ) (T Y : Finset ℕ) (ε : ℝ) : Prop :=
  ∀ X, Word m N X → X ∩ T = Y → grid P X →
    ∃ A, Word m N A ∧ A ∩ T = Y ∧ mass A ≤ 1 - ε

/-- Each trial uses one common choice of holes and short sites. Only the
    second disjunct uses the mass with all ordinary sites present. -/
def Sparse (m N P B : ℕ) (T S Y : Finset ℕ) (ε : ℝ) : Prop :=
  let J := ordinary m N T
  ∃ O ⊆ J, O.card ≤ ⌊ε * N⌋₊ ∧ grid P (J \ O) ∧
    (∀ p ∈ S, p ∣ rowCode B Y p) ∧ Word m N ((J \ O) ∪ Y) ∧
    (mass (J \ O) + mass Y = 1 ∨ 1 + ε ≤ mass J + mass Y)

variable {m N P B : ℕ} {T S Y O W X : Finset ℕ} {L ε : ℝ}

theorem patternUnion (hw : W ⊆ ordinary m N T) (hy : Y ⊆ T) :
    (W ∪ Y) ∩ T = Y ∧ mass (W ∪ Y) = mass W + mass Y := by
  constructor
  · ext n
    simp only [mem_inter,mem_union]
    exact ⟨fun ⟨h,t⟩ => h.resolve_left (fun w => (mem_sdiff.mp (hw w)).2 t),
      fun h => ⟨Or.inr h, hy h⟩⟩
  · exact massUnion (disjoint_left.mpr fun _ w y => (mem_sdiff.mp (hw w)).2 (hy y))

theorem recover (w : Word m N X) (pat : X ∩ T = Y) :
    (ordinary m N T \ (ordinary m N T \ X)) ∪ Y = X := by
  rw [← pat]
  ext n
  simp only [ordinary, mem_union, mem_sdiff, mem_inter]
  constructor
  · rintro (⟨h,k⟩ | ⟨h,_⟩)
    · by_contra b
      exact k ⟨h,b⟩
    · exact h
  · intro h
    by_cases t : n ∈ T
    · exact Or.inr ⟨h,t⟩
    exact Or.inl ⟨⟨w.span h,t⟩,fun k => k.2 h⟩

/-- When the repaired comparison fails, the exact word itself already
    has few ordinary omissions. No lifting hypothesis occurs here. -/
theorem directSmall (hm : 0 < m) (w : Word m N X) (pat : X ∩ T = Y)
    (eq : mass X = 1) (thin : mass (ordinary m N T) + mass Y < 1 + ε) :
    ((ordinary m N T) \ X).card ≤ ⌊ε * N⌋₊ := by
  let J := ordinary m N T
  let H := J \ X
  have sub : H ⊆ J := sdiff_subset
  have hy : Y ⊆ T := pat ▸ inter_subset_right
  have hid : mass (J \ H) + mass Y = 1 := by
    rw [← (patternUnion (show J \ H ⊆ ordinary m N T from sdiff_subset) hy).2,
      recover w pat, eq]
  have diff := massDiff sub
  change mass J + mass Y < 1 + ε at thin
  have small : mass H ≤ ε := by linarith only [thin,hid,diff]
  apply Nat.le_floor
  rw [mul_comm ε]
  exact (omissionCost hm (sub.trans sdiff_subset)).trans
    (mul_le_mul_of_nonneg_left small (by positivity))

/-- On the direct branch the smaller base B suffices for the ordinary part. -/
theorem directBase (r : Rows m N P B T S) (hm : 0 < m)
    (hw : W ⊆ ordinary m N T) (hy : Y ⊆ T)
    (ok : ∀ p ∈ S, p ∣ rowCode B Y p) (eq : mass W + mass Y = 1) : grid B W := by
  have full : grid B (W ∪ Y) := ⟨B, by rw [(patternUnion hw hy).2, eq,mul_one]⟩
  have s : (W ∪ Y) \ Y = W := by
    ext n
    simp only [mem_sdiff, mem_union]
    exact ⟨fun ⟨a,b⟩ => a.resolve_right b,
      fun h => ⟨Or.inl h,fun k => (mem_sdiff.mp (hw h)).2 (hy k)⟩⟩
  rw [← s]
  exact gridDiff subset_union_right full ⟨_, rowsMass r hm hy ok⟩

theorem recordSparse (r : Rows m N P B T S) (hm : 0 < m) (w : Word m N X)
    (pat : X ∩ T = Y) (g : grid P X) (size : ((ordinary m N T) \ X).card ≤ ⌊ε * N⌋₊)
    (branch : mass X = 1 ∨ 1 + ε ≤ mass (ordinary m N T) + mass Y) :
    Sparse m N P B T S Y ε := by
  let J := ordinary m N T
  let H := J \ X
  have hy : Y ⊆ T := pat ▸ inter_subset_right
  have sub : J \ H ⊆ ordinary m N T := sdiff_subset
  have same : (J \ H) ∪ Y = X := recover w pat
  have pair := (gridRows r hm sub hy).mp (by rw [same]; exact g)
  refine ⟨H,sdiff_subset,size,pair.1,pair.2,by rw [same]; exact w,?_⟩
  rw [← (patternUnion sub hy).2, same]
  exact branch

/-- Necessity only uses preparation on the large-margin branch. -/
theorem sparseOfExact (r : Rows m N P B T S) (hm : 0 < m) (big : 10^6 ≤ L)
    (margin : 5000 / L^11 < ε) (prep : Preparation m N P T Y L)
    (ex : Exact m N T Y) : Sparse m N P B T S Y ε := by
  obtain ⟨X,w,pat,eq⟩ := ex
  have g : grid P X := ⟨P,by rw [eq,mul_one]⟩
  by_cases high : 1 + ε ≤ mass (ordinary m N T) + mass Y
  · obtain ⟨a,exc,pools⟩ := prep X w pat g
    obtain ⟨Z,wz,pz,gz,size⟩ := refill hm a
    have small := Nat.le_floor (refillCost a big margin exc pools)
    exact recordSparse r hm wz pz gz (size.trans small) (Or.inr high)
  exact recordSparse r hm w pat g (directSmall hm w pat eq (lt_of_not_ge high)) (Or.inl eq)

/-- The other direction uses the lift only in the repair branch. -/
theorem exactOfSparse (r : Rows m N P B T S) (hm : 0 < m) (hy : Y ⊆ T)
    (margin : 5000 / L^11 < ε) (low : Lower m N P T Y ε) (lift : Lift m N P T Y L)
    (sp : Sparse m N P B T S Y ε) : Exact m N T Y := by
  obtain ⟨H,_,_,g,ok,w,branch⟩ := sp
  let J := ordinary m N T
  have sub : J \ H ⊆ ordinary m N T := sdiff_subset
  obtain ⟨pat,add⟩ := patternUnion sub hy
  rcases branch with eq | large
  · exact ⟨_,w,pat,add.trans eq⟩
  have full := (gridRows r hm sub hy).mpr ⟨g,ok⟩
  apply lift _ w pat full
  · obtain ⟨A,wa,pa,la⟩ := low _ w pat full
    exact ⟨A,wa,pa,la.trans (sub_le_sub_left margin.le _)⟩
  · have top : Word m N (J ∪ Y) := extendWord w
      (union_subset_union sub (Subset.refl _)) (union_subset sdiff_subset (hy.trans r.inside))
    obtain ⟨pt,mt⟩ := patternUnion (Subset.refl (ordinary m N T)) hy
    exact ⟨_,top,pt,by rw [mt]; exact (add_le_add_right margin.le 1).trans large⟩

/-- The precise fixed-pattern equivalence, conditional on the three named inputs. -/
theorem sparseIff (r : Rows m N P B T S) (hm : 0 < m) (hy : Y ⊆ T)
    (big : 10^6 ≤ L) (margin : 5000 / L^11 < ε) (prep : Preparation m N P T Y L)
    (low : Lower m N P T Y ε) (lift : Lift m N P T Y L) :
    Exact m N T Y ↔ Sparse m N P B T S Y ε :=
  ⟨sparseOfExact r hm big margin prep, exactOfSparse r hm hy margin low lift⟩

#print axioms patternUnion
#print axioms recover
#print axioms directSmall
#print axioms directBase
#print axioms recordSparse
#print axioms sparseOfExact
#print axioms exactOfSparse
#print axioms sparseIff
end Gap287.G40
