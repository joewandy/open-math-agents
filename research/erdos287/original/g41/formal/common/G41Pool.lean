import G41Forms
import G41Many
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Choose

/-! Work on the disjoint union of residue classes, with one short polynomial,
one long polynomial and the actual number of prime hits on each group. -/
namespace Gap287.G41.Common
open Finset Real
set_option maxHeartbeats 2300000

/-- Only the residue changes. The labels, forms, wheel and interval are shared. -/
def sampleAt (B : Forms) (M r : ℕ) : Finset ℕ := ({B with r := r} : Forms).sample M

def pooled (B : Forms) (M : ℕ) (R : Finset ℕ) : Finset ℕ := R.biUnion (sampleAt B M)

def eligible (B : Forms) (n i j : ℕ) : Prop :=
  (B.T i n).Prime ∧ (B.T j n).Prime ∧ B.g i+3 ≤ B.g j ∧ B.g j ≤ B.g i+8

/-- The six single-class estimates are inputs. w is the scalar 1/(N₀ I^k). -/
structure Six (B : Forms) (M r : ℕ) (P Q : ℕ → ℝ) (w t : ℝ) : Prop where
  mass : ∑ n ∈ sampleAt B M r, w * P n ^ 2 ≤ 1.00001
  hit : 0.99999*t ≤ ∑ n ∈ sampleAt B M r, w * P n ^ 2 * ∑ i ∈ range 11, B.count n i
  sq : ∑ n ∈ sampleAt B M r, w * P n ^ 2 * (∑ i ∈ range 11, B.count n i ^ 2) ≤
        1.00001*t + 3.398*t^2/11
  cross : ∑ n ∈ sampleAt B M r, w * P n * Q n ≤ 0.00001*t
  extra : ∑ n ∈ sampleAt B M r, w * Q n ^ 2 ≤ 0.47401*t + 0.00001*t^2
  mixed : 0.47399*t - 0.00001*t^2 ≤
    ∑ n ∈ sampleAt B M r, w * P n * Q n * ∑ i ∈ range 11, B.count n i

variable {B : Forms} {M r : ℕ} {R : Finset ℕ} {P Q : ℕ → ℝ} {N I t : ℝ}

theorem disjointClasses (B : Forms) (M : ℕ) (R : Finset ℕ) :
    (↑R : Set ℕ).PairwiseDisjoint (sampleAt B M) := by
  intro r _ s _ ne
  apply disjoint_left.mpr
  intro n hr hs
  exact ne ((mem_filter.mp hr).2.1.symm.trans (mem_filter.mp hs).2.1)

theorem scoreBound (B : Forms) (n : ℕ) : score (B.count n) ≤ (B.k:ℝ)^2 := by
  let L := (range B.k).filter (fun i => (B.T i n).Prime)
  have eq (j : ℕ) : B.count n j = ((L.filter (fun i => B.g i = j)).card:ℝ) := by
    simp only [L,Forms.count,filter_filter,and_comm]
  have sum : ∑ j ∈ range 11, B.count n j ≤ B.k := by
    simp only [eq,← Nat.cast_sum,sum_card_fiberwise_eq_card_filter]
    apply Nat.cast_le.mpr
    exact (card_le_card (filter_subset ..)).trans
      ((card_le_card (filter_subset ..)).trans_eq (card_range B.k))
  have ge : 0 ≤ ∑ j ∈ range 11, B.count n j := sum_nonneg fun j _ =>
    by rw [eq]; positivity
  unfold score
  exact (sub_le_self _ (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sq_nonneg _))).trans
    (pow_le_pow_left₀ ge sum 2)

/-- Apply the square per class, sum its signed surplus, then divide by the
number of classes. No joint independence or cancellation across classes. -/
theorem pooledSurplus (nonempty : R.Nonempty) (np : 0 < N) (ip : 1 ≤ I) (ht : 35 ≤ t)
    (mom : ∀ r ∈ R, Six B M r P Q (1 / (N * I^B.k)) t) :
    1 < ∑ n ∈ pooled B M R, 1 / (R.card * N * I^B.k) * P n^2 * score (B.count n) := by
  have rp : (0:ℝ) < R.card := by exact_mod_cast card_pos.mpr nonempty
  have per (r) (hr : r ∈ R) :
      1 < ∑ n ∈ sampleAt B M r, 1 / (N * I^B.k) * P n^2 * score (B.count n) := by
    obtain ⟨m,h,s,c,e,x⟩ := mom r hr
    exact surplus (w:=fun _ => 1 / (N * I^B.k)) (fun _ _ => by positivity) ht m h s c e x
  have all := sum_lt_sum_of_nonempty nonempty per
  rw [sum_const,nsmul_eq_mul,mul_one,← sum_biUnion (disjointClasses B M R)] at all
  apply lt_of_mul_lt_mul_left _ rp.le
  rw [mul_one,mul_sum]
  refine all.trans_eq (sum_congr rfl fun n _ => ?_)
  field_simp

/-- Pool the uniform fourth bound, without involving the long polynomial. -/
theorem pooledFourth {V : ℝ}
    (four : ∀ r ∈ R, ∑ n ∈ sampleAt B M r, P n^4 ≤ 2*N*(1+V)^(240*B.k)) :
    ∑ n ∈ pooled B M R, P n^4 ≤ 2*(R.card*N)*(1+V)^(240*B.k) := by
  unfold pooled
  rw [sum_biUnion (disjointClasses B M R)]
  apply le_trans (sum_le_sum four)
  rw [sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

/-- Given the normalized fourth bound, one ordered pair of actual labels is
hit on more than M/(k^6 log(M)^(243k)) arguments. -/
theorem manyLabels {v : ℕ → ℝ} (kp : 0 < B.k) (mp : 0 < M) (lp : 0 < log (M:ℝ))
    (nn : ∀ n ∈ pooled B M R, 0 ≤ v n)
    (hs : 1 < ∑ n ∈ pooled B M R, v n * score (B.count n))
    (four : ∑ n ∈ pooled B M R, v n^2 ≤ (log M)^(243*B.k) / M) :
    ∃ i ∈ range B.k, ∃ j ∈ range B.k, ∃ E : Finset ℕ,
      (M:ℝ) / ((B.k:ℝ)^6 * (log M)^(243*B.k)) < E.card ∧
      ∀ n ∈ E, n ∈ pooled B M R ∧ eligible B n i j := by
  let U := pooled B M R
  let L := (range B.k) ×ˢ (range B.k)
  let F := fun n => score (B.count n)
  let d : ℝ := (M:ℝ) / ((B.k:ℝ)^6 * (log M)^(243*B.k))
  have dn : 0 ≤ d := by unfold d; positivity
  have obtainPair (n : ℕ) : ∃ e : ℕ × ℕ, 0 < F n → e ∈ L ∧ eligible B n e.1 e.2 := by
    by_cases h : 0 < F n
    · obtain ⟨g,_,hg,l,_,hl,dist⟩ := occupied h
      obtain ⟨i,hi,gi,pi⟩ := B.label hg
      obtain ⟨j,hj,gj,pj⟩ := B.label hl
      refine ⟨(i,j),fun _ => ⟨mem_product.mpr ⟨hi,hj⟩,pi,pj,?_⟩⟩
      simpa only [gi,gj] using dist
    · exact ⟨(0,0),fun h' => (h h').elim⟩
  choose f hf using obtainPair
  have small : (B.k:ℝ)^4 * ((L.card*⌊d⌋₊ : ℕ) : ℝ) * (∑ n ∈ U, v n^2) ≤ 1 := by
    have eq : L.card = B.k*B.k := by simp [L]
    rw [eq]
    push_cast
    have cap := mul_le_mul_of_nonneg_left (Nat.floor_le dn)
      (show 0 ≤ (B.k:ℝ) * B.k by positivity)
    have cap' := mul_le_mul_of_nonneg_left cap (show 0 ≤ (B.k:ℝ)^4 by positivity)
    apply (mul_le_mul cap' four (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans
    unfold d
    apply le_of_eq
    field_simp
  obtain ⟨⟨i,j⟩,hl,big⟩ := repeated (F:=F) nn (fun n _ => scoreBound B n) hs small f
    (fun n _ h => (hf n h).1)
  refine ⟨i,(mem_product.mp hl).1,j,(mem_product.mp hl).2,
    (U.filter (fun n => 0 < F n)).filter (fun n => f n = (i,j)),Nat.lt_of_floor_lt big,?_⟩
  intro n hn
  obtain ⟨h,e⟩ := mem_filter.mp hn
  obtain ⟨u,pos⟩ := mem_filter.mp h
  have hit := (hf n pos).2
  rw [e] at hit
  exact ⟨u,hit⟩

#print axioms disjointClasses
#print axioms scoreBound
#print axioms pooledSurplus
#print axioms pooledFourth
#print axioms manyLabels
end Gap287.G41.Common
