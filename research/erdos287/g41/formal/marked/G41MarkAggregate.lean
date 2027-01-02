import G41MarkRow
import G41MarkCost

/-! The two endpoint costs suffice simultaneously for all ordinary and
single-long products at a fixed tested label. -/
noncomputable section
namespace Gap287.G41.Marked
open Finset Real Setup Length Rounding Gap287.G41.Polynomial
open scoped Classical
set_option maxHeartbeats 1900000

variable {b : Forms} {M v i : ℕ} {L U : ℕ → ℝ}

theorem weightedExpansion (b : Forms) (M i : ℕ) (V : ℝ) (R : ℕ) (r : Option ℕ) :
    ∑ y ∈ b.sample M, theta (b.T i y) *
        (poly b.k V R b.T none ∅ y * poly b.k V R b.T r ∅ y) =
      ∑ m ∈ rows b.k V R none, ∑ n ∈ rows b.k V R r,
        rowWeight V none m * rowWeight V r n * actualPair b M i m n := by
  simp only [polySum,sum_mul,actualPair]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  apply sum_congr rfl
  intro y _
  ring

theorem rawBound (s : Genuine b v) (big : Family.threshold (Family.exponent 4083 4079) ≤ M)
    (hi : i ∈ range b.k) (low : Weighted b.k v (x b M i 2.997) L)
    (top : Weighted b.k v (x b M i 2.999) U) (r : Option ℕ) :
    |(∑ y ∈ b.sample M, theta (b.T i y) *
        (poly b.k (V b M) (b.W.lcm v) b.T none ∅ y *
         poly b.k (V b M) (b.W.lcm v) b.T r ∅ y)) -
      expected b M * Local.model b.k (V b M) (b.W.lcm v) {i} none r| ≤
      allowance (x b M i 2.999) + allowance (x b M i 2.997) := by
  let A := rows b.k (V b M) (b.W.lcm v) none
  let B := rows b.k (V b M) (b.W.lcm v) r
  let C := fun m n : Fin b.k → ℕ => (2:ℝ)^(support m ∪ support n).card
  have cost {c : ℝ} (l : 1 ≤ c) (h : c ≤ 3) {E : ℕ → ℝ}
      (e : Weighted b.k v (x b M i c) E) :
      (∑ m ∈ A, ∑ n ∈ B, C m n * E (modulus b i m n)) ≤ allowance (x b M i c) :=
    totalCost e fun _ hm _ hn => admissible s big hi hm hn l h
  rw [weightedExpansion,Local.model,mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans _ (add_le_add (cost (by norm_num) (by norm_num) top)
    (cost (by norm_num) (by norm_num) low))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro m hm
  rw [mul_sum,← sum_sub_distrib,← sum_add_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro n hn
  rw [← mul_add]
  exact weightedRow s big hi low top hm hn

#print axioms weightedExpansion
#print axioms rawBound
end Gap287.G41.Marked
