import G41Moment

/- A rational upper bound for the largest sum over a cyclic triple. -/
noncomputable section
namespace Gap287.G41.Moment.Arc
open Finset
open scoped Classical
set_option maxHeartbeats 6000000

def shift (f : ℕ → ℝ) (r j : ℕ) := f ((r+j)%11)

def stencil (f : ℕ → ℝ) (r : ℕ) : ℝ :=
  16*shift f r 0 + (shift f r 1 + shift f r 10)
    - (shift f r 2 + shift f r 9) - 4*(shift f r 3 + shift f r 8)
    - 2*(shift f r 4 + shift f r 7 + shift f r 5 + shift f r 6)

def energy (f : ℕ → ℝ) := (∑ j ∈ range 11, stencil f j ^ 2) / 308
def cost (f : ℕ → ℝ) := (3/11:ℝ)*(∑ j ∈ range 11, f j) + energy f / 16

theorem shifted (f : ℕ → ℝ) (r : ℕ) :
    ∑ j ∈ range 11, shift f r j = ∑ j ∈ range 11, f j := by
  apply sum_bij (fun i _ => (r+i)%11)
  · intro i _
    exact mem_range.mpr (Nat.mod_lt _ (by decide))
  · intro i hi j hj eq
    simp only [mem_range] at hi hj
    omega
  · intro i hi
    rw [mem_range] at hi
    exact ⟨(i+11-r%11)%11,mem_range.mpr (Nat.mod_lt _ (by decide)),by omega⟩
  · intros; rfl

theorem cost_shift (f : ℕ → ℝ) (r : ℕ) : cost (shift f r) = cost f := by
  have eq (j : ℕ) : stencil (shift f r) j = shift (stencil f) r j := by
    have e (s : ℕ) : shift (shift f r) j s = shift f ((r+j)%11) s := by
      unfold shift
      congr 1
      omega
    change stencil (shift f r) j = stencil f ((r+j)%11)
    simp only [stencil,e]
  unfold cost energy
  rw [shifted]
  simp_rw [eq]
  rw [show (∑ j ∈ range 11, shift (stencil f) r j ^ 2) =
        ∑ j ∈ range 11, stencil f j ^ 2 from shifted (fun j => stencil f j ^ 2) r]

def dual (x : ℕ → ℝ) : ℝ :=
  (377*(x 0+x 2) + 310*x 1 - 197*(x 3+x 10) - 116*(x 4+x 9)
     - 66*(x 5+x 8) - 153*(x 6+x 7))/10879

theorem dual_eq (f : ℕ → ℝ) : f 0 + f 1 + f 2 =
    (3/11:ℝ)*(∑ j ∈ range 11, f j) + dual (stencil f) := by
  norm_num [dual,stencil,shift,sum_range_succ]
  ring

private lemma pay (x c : ℝ) :
    c*x/10879 ≤ x^2/4928 + 1232*c^2/10879^2 := by
  linarith only [sq_nonneg (10879*x-2464*c)]

theorem dual_bound (x : ℕ → ℝ) :
    dual x ≤ (∑ i ∈ range 11, x i ^ 2)/308/16 + 5.627 := by
  simp only [dual,sum_range_succ,sum_range_zero]
  norm_num
  linarith only [pay (x 0) 377,pay (x 1) 310,pay (x 2) 377,pay (x 3) (-197),
    pay (x 4) (-116),pay (x 5) (-66),pay (x 6) (-153),pay (x 7) (-153),
    pay (x 8) (-66),pay (x 9) (-116),pay (x 10) (-197)]

theorem window (f : ℕ → ℝ) (r : ℕ) :
    shift f r 0 + shift f r 1 + shift f r 2 ≤ cost f + 5.627 := by
  rw [dual_eq (shift f r),← cost_shift f r]
  unfold cost energy
  linarith only [dual_bound (stencil (shift f r))]

theorem cover (c : ℕ → ℝ)
    (bad : ∀ i ∈ range 11, c i ≠ 0 → ∀ j ∈ range 11, c j ≠ 0 →
      i+3 ≤ j → i+8 < j) :
    ∃ r, ∀ j ∈ range 11, shift c r j ≠ 0 → j ≤ 2 := by
  by_cases ne : ∃ i ∈ range 11, c i ≠ 0
  · obtain ⟨i,hi,hit⟩ := ne
    have near (x y : ℕ) (xx : c (x%11) ≠ 0) (yy : c (y%11) ≠ 0) :
        x%11+3 ≤ y%11 → x%11+8 < y%11 :=
      bad _ (mem_range.mpr (Nat.mod_lt _ (by decide))) xx _
        (mem_range.mpr (Nat.mod_lt _ (by decide))) yy
    have center : c (i%11) ≠ 0 := by rwa [Nat.mod_eq_of_lt (mem_range.mp hi)]
    by_cases left : c ((i+9)%11) ≠ 0
    · refine ⟨i+9, fun j hj h => ?_⟩
      rw [mem_range] at hj
      have a := near _ _ center h
      have b := near _ _ h center
      have d := near _ _ left h
      have e := near _ _ h left
      omega
    by_cases mid : c ((i+10)%11) ≠ 0
    · refine ⟨i+10, fun j hj h => ?_⟩
      rw [mem_range] at hj
      have a := near _ _ center h
      have b := near _ _ h center
      have d := near _ _ mid h
      have e := near _ _ h mid
      have ex : (i+10+j)%11 ≠ (i+9)%11 := fun eq => left (by rwa [← eq])
      omega
    refine ⟨i, fun j hj h => ?_⟩
    rw [mem_range] at hj
    have a := near _ _ center h
    have b := near _ _ h center
    have d : (i+j)%11 ≠ (i+9)%11 := fun eq => left (by rwa [← eq])
    have e : (i+j)%11 ≠ (i+10)%11 := fun eq => mid (by rwa [← eq])
    omega
  · refine ⟨0, fun j hj h => ?_⟩
    exact False.elim (ne ⟨_, mem_range.mpr (Nat.mod_lt _ (by decide)), h⟩)

theorem pay_window (c f : ℕ → ℝ) (major : ∀ i ∈ range 11, c i ≤ f i)
    (bad : ∀ i ∈ range 11, c i ≠ 0 → ∀ j ∈ range 11, c j ≠ 0 →
      i+3 ≤ j → i+8 < j) :
    ∑ i ∈ range 11, c i ≤ cost f + 5.627 := by
  obtain ⟨r,hr⟩ := cover c bad
  have eq : ∑ i ∈ range 3, shift c r i = ∑ i ∈ range 11, shift c r i := by
    apply sum_subset (range_mono (by decide))
    intro i hi h
    exact by_contra fun ne => h (mem_range.mpr (by have := hr i hi ne; omega))
  rw [← shifted c r,← eq]
  apply le_trans (b := ∑ i ∈ range 3, shift f r i)
  · exact sum_le_sum fun i _ => major _ (mem_range.mpr (Nat.mod_lt _ (by decide)))
  · simpa [sum_range_succ] using window f r

variable (b : Sample)

def buckets (u : ℕ → ℕ → ℝ) (n j : ℕ) :=
  ∑ i ∈ labelSet b j, u i n

def small (d : ℝ) (u : ℕ → ℕ → ℝ) : Prop :=
  ∑ n ∈ b.nodes, short b n * cost (buckets b u n) ≤ 0.8391 * rate b d

variable {b} {d : ℝ} {u : ℕ → ℕ → ℝ}
theorem separated (l : Local b d) (low : 35 ≤ rate b d)
    (positive : ∀ i n, 0 ≤ u i n)
    (onPrime : ∀ i ∈ b.labels, ∀ n ∈ b.nodes, (b.T i n).Prime → u i n = 1)
    (h : small b d u) :
    ∃ n ∈ b.nodes, ∃ i ∈ range 11, count b n i ≠ 0 ∧
      ∃ j ∈ range 11, count b n j ≠ 0 ∧ i+3 ≤ j ∧ j ≤ i+8 := by
  by_contra! bad
  have charge (n : ℕ) (hn : n ∈ b.nodes) :
      short b n * total b n ≤ short b n * cost (buckets b u n) + 5.627 * short b n := by
    have major : ∀ j ∈ range 11, count b n j ≤ buckets b u n j := by
      intro j _
      apply sum_le_sum
      intro i hi
      by_cases hp : (b.T i n).Prime
      · rw [one,if_pos hp,onPrime i (mem_filter.mp hi).1 n hn hp]
      · rw [one,if_neg hp]
        exact positive i n
    have costBound := pay_window (count b n) (buckets b u n) major (bad n hn)
    have nn : 0 ≤ short b n := mul_nonneg b.wp (sq_nonneg _)
    unfold total
    linarith only [mul_le_mul_of_nonneg_left costBound nn]
  have up := sum_le_sum charge
  rw [sum_add_distrib,← mul_sum] at up
  unfold small at h
  linarith only [up,h,l.mass,low,prime l low]

#print axioms separated

#print axioms cost_shift
#print axioms dual_eq
#print axioms dual_bound
#print axioms pay_window
end Gap287.G41.Moment.Arc
