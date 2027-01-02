import Joint

/-! A single positive-weight argument satisfying all the restrictions at once. -/
noncomputable section
namespace Gap287.G41.Direct.Joint
open Finset Moment Credit Signed
open scoped Classical
set_option maxHeartbeats 3000000

variable {b : Sample} {A F : ℕ → ℝ} {T : ℝ} {n r : ℕ}

theorem low_cost (w : Test A F) (e : Estimates b A T) (bad : ¬ Separated b) :
    ∃ n ∈ b.nodes, 0 < short b n ∧ ∃ r ∈ range 11, Fits b n r ∧ cost b F n r < 92.06049 := by
  obtain ⟨s, hs⟩ := cover bad
  have u := budget_bound w e
  rw [← charged_eq w hs, charged, weight, mul_sum] at u
  by_contra! h
  apply u.not_ge
  apply sum_le_sum
  intro n hn
  rw [mul_comm]
  rcases (show 0 ≤ short b n from mul_nonneg b.wp (sq_nonneg _)).eq_or_lt with z | p
  · simp [← z]
  exact mul_le_mul_of_nonneg_left (h n hn p (s n) (hs n hn).1 (hs n hn).2) p.le

private theorem four (c : ℕ) (f : ℝ) (hf : 0 ≤ f) (u : point c f < 92.1) :
    (4:ℝ) ≤ c := by
  have v : 4 ≤ c := by
    by_contra! h
    have a : (c:ℝ) ≤ 3 := by exact_mod_cast (show c ≤ 3 from by omega)
    unfold point at u
    linarith only [u, sq_nonneg ((c:ℝ)-3), a, mul_nonneg (Nat.cast_nonneg c) hf]
  exact_mod_cast v

theorem occupied (w : Test A F) (u : cost b F n r < 92.1) :
    ∀ j ∈ range 3, 4 ≤ Arc.shift (Moment.count b n) r j := by
  intro j hj
  let f (k : ℕ) := inGroup b F n ((r+k)%11)
  let c := Arc.shift (Moment.count b n) r
  have h (k : ℕ) (_ : k ∈ range 3) : 0 ≤ point (c k) (f k) :=
    add_nonneg (sq_nonneg _) (mul_nonneg (count_nonneg b n _) (score_nonneg b w n _))
  have a : point (Moment.count b n ((r+j)%11)) (f j) < 92.1 :=
    (single_le_sum h hj).trans_lt u
  rw [Arc.shift, countCard]
  rw [countCard] at a
  exact four _ _ (score_nonneg b w n _) a

/-- The tangent at c = 8 gives 105 - 10 c. Three such terms already
cost at least 95 if the total count is at most 22. -/
theorem many (w : Test A F) (h : Fits b n r) (u : cost b F n r < 92.1) :
    23 ≤ total b n := by
  have tangent (j : ℕ) : 105 - 10 * Moment.count b n j ≤
      point (Moment.count b n j) (inGroup b F n j) := by
    unfold point
    linarith only [sq_nonneg (Moment.count b n j - 8),
      mul_nonneg (count_nonneg b n j) (score_nonneg b w n j)]
  have v : 315 - 10 * total b n ≤ cost b F n r := by
    rw [total, ← supported h (Moment.count b n) (fun _ z => z), window, cost, window, mul_sum]
    rw [show (315:ℝ) = ∑ _j ∈ range 3, (105:ℝ) by norm_num, ← sum_sub_distrib]
    exact sum_le_sum fun _ _ => tangent _
  have t : 22 < total b n := by linarith only [v,u]
  have cast (k : ℕ) (a : (22:ℝ) < k) : (23:ℝ) ≤ k := by
    have q : 22 < k := by exact_mod_cast a
    exact_mod_cast (show 23 ≤ k from q)
  simp only [total, countCard, ← Nat.cast_sum] at t ⊢
  exact cast _ t

theorem light (w : Test A F) (u : cost b F n r < 92.1) :
    window (inGroup b F n) r < 8.5 := by
  have t := triple_lower b w (t := 8.5) (by norm_num) (by norm_num) n r
  by_contra! high
  rw [perTriple, min_eq_right high] at t
  linarith only [t,u]

def Witness (b : Sample) (F : ℕ → ℝ) :=
  ∃ n ∈ b.nodes, 0 < short b n ∧ ∃ r ∈ range 11, Fits b n r ∧
    cost b F n r < 92.06049 ∧
    (∀ j ∈ range 3, 4 ≤ Arc.shift (Moment.count b n) r j) ∧
    23 ≤ total b n ∧ window (inGroup b F n) r < 8.5

theorem witness (w : Test A F) (e : Estimates b A T) (bad : ¬ Separated b) :
    Witness b F := by
  obtain ⟨n, hn, p, r, hr, h, u⟩ := low_cost w e bad
  have q : cost b F n r < 92.1 := by linarith only [u]
  exact ⟨n, hn, p, r, hr, h, u, occupied w q, many w h q, light w q⟩

#print axioms low_cost
#print axioms occupied
#print axioms many
#print axioms light
#print axioms witness
end Gap287.G41.Direct.Joint
