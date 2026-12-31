import G38Main

namespace Gap287.G39
open Finset Gap287.G38
set_option maxHeartbeats 2000000

/-- Exactly one weighted sample and one aggregate upper bound, including its diagonal. -/
structure Sample (M : ℕ) where
  R : ℕ
  S : ℕ
  D : ℕ
  u : ℕ
  X : Finset ℕ
  H : Hits
  g : Groups
  h : ℕ → ℕ
  b : ℕ → ℕ
  w : ℕ → ℝ
  T : ℝ
  geo : Geometry M R S D u X H g h b
  pos : ∀ n ∈ X, 0 ≤ w n
  size : 15 ≤ T
  mass : ∑ n ∈ X, w n ≤ 1.001
  rate : 0.999*T ≤ ∑ n ∈ X, w n * (H n).card
  cost : ∑ n ∈ X, w n * within H g n ≤ 1.001*T + 0.930*T^2

variable {M : ℕ}

/-- A one-sided lower bound without dividing by the total weight. -/
theorem margin (a : Sample M) :
    0.06 ≤ ∑ n ∈ a.X, a.w n * (((a.H n).card : ℝ)^2 - within a.H a.g n) := by
  have point (n : ℕ) (h : n ∈ a.X) :
      2*a.T*(a.w n * (a.H n).card) ≤ a.T^2*a.w n + a.w n * within a.H a.g n +
        a.w n * (((a.H n).card : ℝ)^2 - within a.H a.g n) := by
    linarith only [mul_nonneg (a.pos n h) (sq_nonneg (a.T-(a.H n).card))]
  have h := sum_le_sum (s := a.X) point
  simp only [sum_add_distrib, ← mul_sum] at h
  have ht : 0 ≤ a.T := le_trans (by norm_num) a.size
  linarith only [h, a.cost, a.size, mul_le_mul_of_nonneg_left a.mass (sq_nonneg a.T),
    mul_le_mul_of_nonneg_left a.rate ht, mul_le_mul_of_nonneg_left a.size ht]

/-- The geometry and moments imply one common pair for all exact sets. -/
theorem one (a : Sample M) : Pair M := by
  by_contra bad
  have equal (n : ℕ) (hn : n ∈ a.X) (i j : ℕ) (hi : i ∈ a.H n) (hj : j ∈ a.H n) :
      a.g i = a.g j := by
    have no (x y : ℕ) (hx : x ∈ a.H n) (hy : y ∈ a.H n) (h : a.g x < a.g y) : False := by
      obtain ⟨_,_,pos,last,_,miss⟩ := crossPair a.geo hn hx hy h rfl
      exact bad ⟨_,pos,last,miss⟩
    exact le_antisymm (le_of_not_gt (no j i hj hi)) (le_of_not_gt (no i j hi hj))
  have clean (n : ℕ) (hn : n ∈ a.X) : ((a.H n).card : ℝ)^2 = within a.H a.g n := by
    rw [splitHits n a.g (Subset.refl (a.H n)), add_eq_left]
    apply sum_eq_zero
    intro p hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    exact if_neg (fun t => t.2 (equal n hn _ _ hx hy))
  have z : ∑ n ∈ a.X, a.w n * (((a.H n).card : ℝ)^2 - within a.H a.g n) = 0 := by
    apply sum_eq_zero
    exact fun n hn => by rw [clean n hn,sub_self,mul_zero]
  linarith only [z,margin a]

theorem family {r : ℕ} (hr : 0 < r) (smp : Sample (10*3181^r)) :
    (∃ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ), StrictMono s ∧
      1 < s ⟨0,by omega⟩ ∧ (∑ i, 1 / (s i : ℝ)) = 1 ∧ s ⟨k-1,by omega⟩ = 10*3181^r) ∧
    (∀ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ), StrictMono s →
      1 < s ⟨0,by omega⟩ → (∑ i, 1 / (s i : ℝ)) = 1 → s ⟨k-1,by omega⟩ = 10*3181^r →
      ∃ i j : Fin k, j.val = i.val + 1 ∧ s i + 3 ≤ s j) :=
  familyFromPair hr (one smp)

#print axioms margin
#print axioms one
#print axioms family
end Gap287.G39
