import Composite

/-! A cyclic triple covering all prime hits at each sample point.
The choice can vary with n. The composite tests take the minimum over
all eleven starts at that n, so their statements need no prime counts. -/
noncomputable section
namespace Gap287.G41.Direct.Joint
open Finset Moment Credit Signed
open scoped Classical
set_option maxHeartbeats 3000000

variable {b : Sample} {A F : ℕ → ℝ} {T : ℝ}

def weight (b : Sample) := ∑ n ∈ b.nodes, short b n

def window (f : ℕ → ℝ) (r : ℕ) := ∑ j ∈ range 3, Arc.shift f r j

def Fits (b : Sample) (n r : ℕ) :=
  ∀ j ∈ range 11, Arc.shift (Moment.count b n) r j ≠ 0 → j ≤ 2

def Cover (b : Sample) (r : ℕ → ℕ) :=
  ∀ n ∈ b.nodes, r n ∈ range 11 ∧ Fits b n (r n)

theorem cover (bad : ¬ Separated b) : ∃ r, Cover b r := by
  unfold Separated at bad
  push Not at bad
  have h (n : ℕ) : ∃ r, n ∈ b.nodes → r ∈ range 11 ∧ Fits b n r := by
    by_cases hn : n ∈ b.nodes
    · obtain ⟨r, hr⟩ := Arc.cover (Moment.count b n) (bad n hn)
      refine ⟨r % 11, fun _ => ⟨mem_range.mpr (Nat.mod_lt _ (by decide)), ?_⟩⟩
      simpa only [Fits, Arc.shift, Nat.mod_add_mod] using hr
    · exact ⟨0, fun yes => (hn yes).elim⟩
  exact ⟨fun n => (h n).choose, fun n => (h n).choose_spec⟩

variable {n r : ℕ}

theorem supported (h : Fits b n r) (g : ℕ → ℝ)
    (zero : ∀ j, Moment.count b n j = 0 → g j = 0) :
    window g r = ∑ j ∈ range 11, g j := by
  rw [window, ← Arc.shifted g r]
  apply sum_subset (range_mono (by decide))
  intro j hj hj'
  apply zero
  exact by_contra fun ne => hj' (mem_range.mpr (by have := h j hj ne; omega))

def point (c f : ℝ) := (13 - c)^2 + c*f

def cost (b : Sample) (F : ℕ → ℝ) (n r : ℕ) :=
  window (fun g => point (Moment.count b n g) (inGroup b F n g)) r

def charged (b : Sample) (F : ℕ → ℝ) (r : ℕ → ℕ) :=
  ∑ n ∈ b.nodes, short b n * cost b F n (r n)

def budget (b : Sample) (F : ℕ → ℝ) :=
  507 * weight b - 26 * primeMass b + J b + off b F

theorem cost_identity (F : ℕ → ℝ) (h : Fits b n r) :
    cost b F n r = 507 - 26 * total b n + (∑ j ∈ range 11, (Moment.count b n j)^2) +
      ∑ j ∈ range 11, Moment.count b n j * inGroup b F n j := by
  have eq (c f : ℝ) : point c f = 169 - 26*c + c^2 + c*f := by unfold point; ring
  rw [total, ← supported h (Moment.count b n) (fun _ z => z),
    ← supported h (fun j => (Moment.count b n j)^2) (fun _ z => by simp [z]),
    ← supported h (fun j => Moment.count b n j * inGroup b F n j) (fun _ z => by simp [z])]
  simp only [cost, window, Arc.shift, eq, sum_add_distrib, sum_sub_distrib, ← mul_sum,
    sum_const, card_range, nsmul_eq_mul]
  norm_num

/-- This is an equality for the selected triples. The numerical bound
applies only after weighting and summing. -/
theorem charged_eq (w : Test A F) {s : ℕ → ℕ} (hs : Cover b s) :
    charged b F s = budget b F := by
  rw [charged, budget, weight, primeMass, J, off_grouped b w]
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro n hn
  rw [cost_identity F (hs n hn).2]
  simp only [mul_sum, mul_add, mul_sub]
  ring

theorem weight_nonneg (b : Sample) : 0 ≤ weight b :=
  sum_nonneg fun _ _ => mul_nonneg b.wp (sq_nonneg _)

theorem budget_bound (w : Test A F) (e : Estimates b A T) :
    budget b F < 92.06049 * weight b := by
  unfold budget weight
  linarith only [with_composites w e, e.low, e.hit, e.cap]

theorem under_failure (w : Test A F) (e : Estimates b A T) (bad : ¬ Separated b) :
    ∃ s, Cover b s ∧ charged b F s = budget b F ∧ charged b F s < 92.1 * weight b := by
  obtain ⟨s, hs⟩ := cover bad
  refine ⟨s, hs, charged_eq w hs, ?_⟩
  linarith only [charged_eq w hs, budget_bound w e, weight_nonneg b]

theorem count_nonneg (b : Sample) (n j : ℕ) : 0 ≤ Moment.count b n j := by
  rw [countCard]
  positivity

theorem score_nonneg (b : Sample) (w : Test A F) (n j : ℕ) : 0 ≤ inGroup b F n j :=
  sum_nonneg fun _ _ => w.nonneg _

theorem point_lower {c f t : ℝ} (hc : 0 ≤ c) (hf : 0 ≤ f) (ht : 0 ≤ t) :
    (13 - t/4) * min f t ≤ point c f := by
  let x := min f t
  have hx : 0 ≤ x := le_min hf ht
  have h₁ : x ≤ t := min_le_right _ _
  have h₂ : x ≤ f := min_le_left _ _
  change (13 - t/4) * x ≤ (13-c)^2 + c*f
  linarith only [sq_nonneg (13-c-x/2), mul_nonneg hx (sub_nonneg.mpr h₁),
    mul_nonneg hc (sub_nonneg.mpr h₂)]

def perGroup (b : Sample) (F : ℕ → ℝ) (t : ℝ) (n r : ℕ) :=
  window (fun j => min (inGroup b F n j) t) r

def perTriple (b : Sample) (F : ℕ → ℝ) (t : ℝ) (n r : ℕ) :=
  min (window (inGroup b F n) r) t

/-- Weighted total of the minimum, retaining the sample denominator. -/
def least (b : Sample) (d : ℕ → ℕ → ℝ) :=
  ∑ n ∈ b.nodes, short b n * (range 11).inf' (by simp) (d n)

theorem group_lower (b : Sample) (w : Test A F) {t : ℝ} (ht : 0 ≤ t) (n r : ℕ) :
    (13 - t/4) * perGroup b F t n r ≤ cost b F n r := by
  rw [perGroup, window, mul_sum, cost, window]
  apply sum_le_sum
  intro j _
  exact point_lower (count_nonneg b n _) (score_nonneg b w n _) ht

theorem triple_le_group (b : Sample) (w : Test A F) {t : ℝ} (ht : 0 ≤ t) (n r : ℕ) :
    perTriple b F t n r ≤ perGroup b F t n r := by
  let f := Arc.shift (inGroup b F n) r
  change min (∑ j ∈ range 3, f j) t ≤ ∑ j ∈ range 3, min (f j) t
  by_cases small : ∀ j ∈ range 3, f j ≤ t
  · apply (min_le_left _ _).trans
    exact sum_le_sum fun j hj => le_min le_rfl (small j hj)
  push Not at small
  obtain ⟨j, hj, large⟩ := small
  have h (k : ℕ) (_ : k ∈ range 3) : 0 ≤ min (f k) t :=
    le_min (score_nonneg b w n _) ht
  exact (min_le_right _ _).trans ((le_min large.le le_rfl).trans (single_le_sum h hj))

theorem triple_lower (b : Sample) (w : Test A F) {t : ℝ} (ht : 0 ≤ t)
    (u : t ≤ 52) (n r : ℕ) :
    (13 - t/4) * perTriple b F t n r ≤ cost b F n r :=
  (mul_le_mul_of_nonneg_left (triple_le_group b w ht n r)
    (by linarith only [u] : 0 ≤ 13 - t/4)).trans (group_lower b w ht n r)

theorem least_bound (w : Test A F) (bad : ¬ Separated b)
    (d : ℕ → ℕ → ℝ) {k : ℝ} (hk : 0 ≤ k)
    (h : ∀ n r, k * d n r ≤ cost b F n r) : k * least b d ≤ budget b F := by
  obtain ⟨s, hs⟩ := cover bad
  rw [← charged_eq w hs, charged, least, mul_sum]
  apply sum_le_sum
  intro n hn
  rw [mul_left_comm]
  have a := inf'_le (d n) (hs n hn).1
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left a hk).trans (h n (s n)))
    (mul_nonneg b.wp (sq_nonneg _))

theorem cap6 (w : Test A F) (bad : ¬ Separated b) :
    11.5 * least b (perGroup b F 6) ≤ budget b F := by
  apply least_bound w bad _ (by norm_num)
  intro n r
  linarith only [group_lower b w (t := 6) (by norm_num) n r]

theorem cap85 (w : Test A F) (bad : ¬ Separated b) :
    10.875 * least b (perTriple b F 8.5) ≤ budget b F := by
  apply least_bound w bad _ (by norm_num)
  intro n r
  linarith only [triple_lower b w (t := 8.5) (by norm_num) (by norm_num) n r]

theorem necessary (w : Test A F) (e : Estimates b A T) (bad : ¬ Separated b) :
    least b (perGroup b F 6) < 8.00526 * weight b ∧
      least b (perTriple b F 8.5) < 8.46534 * weight b :=
  ⟨by linarith only [cap6 w bad, budget_bound w e, weight_nonneg b],
   by linarith only [cap85 w bad, budget_bound w e, weight_nonneg b]⟩

theorem separate6 (w : Test A F) (e : Estimates b A T)
    (h : 8.00526 * weight b ≤ least b (perGroup b F 6)) : Separated b :=
  by_contra fun bad => (necessary w e bad).1.not_ge h

theorem separate85 (w : Test A F) (e : Estimates b A T)
    (h : 8.46534 * weight b ≤ least b (perTriple b F 8.5)) : Separated b :=
  by_contra fun bad => (necessary w e bad).2.not_ge h

#print axioms cover
#print axioms cost_identity
#print axioms charged_eq
#print axioms budget_bound
#print axioms under_failure
#print axioms point_lower
#print axioms group_lower
#print axioms triple_le_group
#print axioms triple_lower
#print axioms least_bound
#print axioms cap6
#print axioms cap85
#print axioms necessary
#print axioms separate6
#print axioms separate85
end Gap287.G41.Direct.Joint
