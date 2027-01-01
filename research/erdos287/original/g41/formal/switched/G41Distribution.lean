import G41SquareLoss

/-! Reindex the original weighted sum by the labelled products. No
injectivity or equidistribution of the integer form is assumed. -/
noncomputable section
namespace Gap287.G41.Switched
open Finset Substitution Real
set_option maxHeartbeats 3200000

variable {V l r : ℝ} {S : Finset ℕ} {T : ℕ → ℕ} {W : ℕ → ℝ}

theorem fibreReindex (V : ℝ) (x : List ℕ) (W : ℕ → ℝ)
    (cut : ∀ i ∈ S, (T i:ℝ) ∈ Set.Ioc l r) :
    (∑ i ∈ S, W i * (fibre V x (T i)).card) =
    ∑ y ∈ hits V x l r, ∑ i ∈ S with T i = y.prod, W i := by
  simp only [sum_filter]
  rw [sum_comm (s := hits V x l r)]
  apply sum_congr rfl
  intro i hi
  have e : ((hits V x l r).filter fun y => T i = y.prod) = fibre V x (T i) := by
    ext y
    simp only [hits,fibre,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2.symm⟩,fun h => ⟨⟨h.1,h.2.symm ▸ cut i hi⟩,h.2.symm⟩⟩
  rw [← sum_filter,e,sum_const,nsmul_eq_mul,mul_comm]

def products (S : Finset ℕ) (W : ℕ → ℝ) (T : ℕ → ℕ) (V l r : ℝ) :=
  ∑ x ∈ negativeSet, weight x *
    ∑ y ∈ hits V x l r, ∑ i ∈ S with T i = y.prod, W i

def squares (S : Finset ℕ) (W : ℕ → ℝ) (T : ℕ → ℕ) (V r : ℝ) :=
  (2:ℝ)^17 * ∑ p ∈ squarePrimes V r, ∑ i ∈ S with p^2 ∣ T i, W i

theorem weightedLists (V : ℝ) (W : ℕ → ℝ)
    (cut : ∀ i ∈ S, (T i:ℝ) ∈ Set.Ioc l r) :
    (∑ i ∈ S, W i * labelled V (T i)) = products S W T V l r := by
  simp only [labelled,mul_sum]
  rw [sum_comm,products]
  apply sum_congr rfl
  intro x _
  rw [← fibreReindex V x W cut,mul_sum]
  apply sum_congr rfl
  intro i _
  exact mul_left_comm _ _ _

theorem weightedSquares (V r : ℝ) (S : Finset ℕ) (W : ℕ → ℝ) (T : ℕ → ℕ) :
    (∑ i ∈ S, W i * squarePrice V r (T i)) = squares S W T V r := by
  simp only [squarePrice,squares,mul_sum,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro i _
  split <;> ring

theorem distribution (vp : 0 < V) (lp : 0 < l)
    (lo : V ≤ log l) (hi : log r ≤ (1+0.0000000001)*V)
    (cut : ∀ i ∈ S, (T i:ℝ) ∈ Set.Ioc l r) (nn : ∀ i ∈ S, 0 ≤ W i) :
    (∑ i ∈ S, W i * Test.reverse V (T i)) ≤
      products S W T V l r + squares S W T V r := by
  rw [← weightedLists V W cut,← weightedSquares,← sum_add_distrib]
  apply sum_le_sum
  intro i m
  obtain ⟨a,b⟩ := cut i m
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left
    (pointwise vp (lo.trans (log_le_log lp a.le)) ((log_le_log (lp.trans a) b).trans hi) b) (nn i m)

theorem switchedUpper (b : Moment.Sample) (P : ℕ → ℝ) (i j : ℕ)
    (vp : 0 < V) (lp : 0 < l) (lo : V ≤ log l) (hi : log r ≤ (1+0.0000000001)*V)
    (cut : ∀ n ∈ b.nodes, (b.T j n:ℝ) ∈ Set.Ioc l r) :
    Test.upper b V P i j Test.reverse ≤
      products b.nodes (Test.base b V P i) (b.T j) V l r +
      squares b.nodes (Test.base b V P i) (b.T j) V r := by
  apply distribution vp lp lo hi cut
  intro n _
  exact mul_nonneg (mul_nonneg b.wp (sq_nonneg _))
    (div_nonneg ArithmeticFunction.vonMangoldt_nonneg vp.le)

#print axioms fibreReindex
#print axioms weightedLists
#print axioms weightedSquares
#print axioms distribution
#print axioms switchedUpper
end Gap287.G41.Switched
