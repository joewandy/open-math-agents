import G41PairRound
import G41RowBudget
import G41RoundScale

/-! Sum the rounding error over all row pairs of the two actual polynomials. -/
noncomputable section
namespace Gap287.G41.Rounding
open Real Finset Setup Length Gap287.G41.Polynomial
set_option maxHeartbeats 1800000

variable {b : Forms} {v M k R : ℕ} {u : ℝ} {l r : Option ℕ}

theorem productBound {m n : Fin k → ℕ}
    (hm : Squarefree (∏ i, m i)) (hn : Squarefree (∏ i, n i))
    (size : ∀ p ∈ support m ∪ support n, 2^1000 ≤ p) :
    (2^(support m ∪ support n).card)^1000 ≤ (∏ i, m i) * ∏ i, n i := by
  have le : (2^1000)^(support m ∪ support n).card ≤
      ∏ p ∈ support m ∪ support n, p := by
    rw [← prod_const]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) size
  rw [← pow_mul,Nat.mul_comm 1000,pow_mul] at le
  apply le.trans
  have pos := Nat.mul_pos (Nat.pos_of_ne_zero hm.ne_zero) (Nat.pos_of_ne_zero hn.ne_zero)
  apply Nat.le_of_dvd pos
  have h := Nat.prod_primeFactors_dvd ((∏ i, m i)*(∏ i, n i))
  rw [Nat.primeFactors_mul hm.ne_zero hn.ne_zero] at h
  exact h

theorem localCost (s : Genuine b v) (vp : 0 < u)
    {m n : Fin b.k → ℕ} (hm : m ∈ rows b.k u (b.W.lcm v) l)
    (hn : n ∈ rows b.k u (b.W.lcm v) r) :
    (2:ℝ)^(support m ∪ support n).card ≤ exp (0.001*u) := by
  have h := productBound (rowSquarefree hm) (rowSquarefree hn)
    (fun _ hp => (bothFree s hm hn hp).2.2.2)
  have z : ((2:ℝ)^(support m ∪ support n).card)^1000 ≤
      (↑(∏ i, m i : ℕ):ℝ) * (↑(∏ i, n i : ℕ):ℝ) := by exact_mod_cast h
  apply (pow_le_pow_iff_left₀ (by positivity) (exp_pos _).le (by decide : (1000:ℕ) ≠ 0)).mp
  apply z.trans
  apply (mul_le_mul (rowProduct vp hm) (rowProduct vp hn) (by positivity) (exp_pos _).le).trans
  rw [← exp_add,← exp_nat_mul]
  apply exp_le_exp.mpr
  push_cast
  linarith only [vp]

variable (big : Family.threshold (Family.exponent 4083 4079) ≤ M)
include big

theorem countAt (b : Forms) (R : ℕ) (l : Option ℕ) :
    ((rows b.k (V b M) R l).card:ℝ) ≤ exp (0.4875 * V b M) := by
  have h := countRows (logPower b big) b.k R l
  apply h.trans
  apply le_trans (mul_le_mul_of_nonneg_left (rowOverhead b big) (exp_pos _).le)
  rw [← exp_add,show 0.4865*V b M+0.001*V b M = 0.4875*V b M by ring]

theorem weightedError (s : Genuine b v)
    {m n : Fin b.k → ℕ} (hm : m ∈ rows b.k (V b M) (b.W.lcm v) l)
    (hn : n ∈ rows b.k (V b M) (b.W.lcm v) r) :
    |rowWeight (V b M) l m * rowWeight (V b M) r n *
        (∑ x ∈ b.sample M, term b.T m x * term b.T n x) -
      Length.mass b M * (rowWeight (V b M) l m * rowWeight (V b M) r n *
        ∏ p ∈ support m ∪ support n, avg p (owner m p) (owner n p))| ≤
    exp (0.001*V b M) := by
  have vp := logPower b big
  have a := (Rate.logs b.size).1
  have el : 19 < log (b.k:ℝ) := by linarith only [a]
  obtain ⟨ml,mu⟩ := rowWeightBound vp el hm
  obtain ⟨nl,nu⟩ := rowWeightBound vp el hn
  rw [mul_left_comm (Length.mass b M),← mul_sub,abs_mul,abs_of_nonneg (mul_nonneg ml nl)]
  apply (mul_le_of_le_one_left (abs_nonneg _) (mul_le_one₀ mu nl nu)).trans
  have mp : 0 < M := by have := Forms.large big;omega
  exact (rowError s mp hm hn).trans (localCost s vp hm hn)

theorem rawError (s : Genuine b v) (l r : Option ℕ) :
    |(∑ x ∈ b.sample M, poly b.k (V b M) (b.W.lcm v) b.T l ∅ x *
        poly b.k (V b M) (b.W.lcm v) b.T r ∅ x) -
      Length.mass b M * model b.k (V b M) (b.W.lcm v) l r| ≤
    exp (0.98*V b M) := by
  have vp := logPower b big
  rw [expand,model,mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_card_nsmul _ _ (exp (0.4875*V b M) * exp (0.001*V b M)) ?_).trans
  · rw [nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right (countAt big b _ l) (by positivity)).trans
    rw [← exp_add,← exp_add]
    exact exp_le_exp.mpr (by linarith only [vp])
  intro m hm
  rw [mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_card_nsmul _ _ (exp (0.001*V b M)) (fun _ hn => weightedError big s hm hn)).trans
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (countAt big b _ r) (exp_pos _).le

theorem normalized (s : Genuine b v) (l r : Option ℕ) :
    |(∑ x ∈ b.sample M, 1/(Length.mass b M * (I b.k (V b M) (b.W.lcm v))^b.k) *
        poly b.k (V b M) (b.W.lcm v) b.T l ∅ x * poly b.k (V b M) (b.W.lcm v) b.T r ∅ x) -
      model b.k (V b M) (b.W.lcm v) l r / (I b.k (V b M) (b.W.lcm v))^b.k| ≤
    exp (-0.01*V b M) := by
  let d := Length.mass b M * (I b.k (V b M) (b.W.lcm v))^b.k
  have vp := logPower b big
  have np := (exp_pos _).trans_le (lowerMass b big s)
  have unit := one_le_pow₀ (n := b.k) (Ipos b.k (b.W.lcm v) vp)
  have low : exp (0.998*V b M) ≤ d :=
    (lowerMass b big s).trans (le_mul_of_one_le_right np.le unit)
  have dp := (exp_pos _).trans_le low
  have norm (z : ℝ) : z / (I b.k (V b M) (b.W.lcm v))^b.k =
      1/d * (Length.mass b M*z) := by
    unfold d
    rw [div_mul_eq_mul_div,one_mul,mul_div_mul_left _ _ np.ne']
  simp only [mul_assoc]
  rw [← mul_sum,norm,← mul_sub,abs_mul,abs_of_pos (one_div_pos.mpr dp),
    div_mul_eq_mul_div,one_mul,div_le_iff₀ dp]
  apply (rawError big s l r).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left low (exp_pos _).le)
  rw [← exp_add]
  exact exp_le_exp.mpr (by linarith only [vp])

#print axioms productBound
#print axioms localCost
#print axioms countAt
#print axioms weightedError
#print axioms rawError
#print axioms normalized
end Gap287.G41.Rounding
