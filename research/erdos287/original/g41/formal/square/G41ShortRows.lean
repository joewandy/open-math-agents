import G41RowBudget
import G41RoundScale
import G41Progression

/-! A short polynomial allows no long coordinate. Its product cutoff
is exactly exp(.0125 V), independently of the omitted roots. -/
noncomputable section
namespace Gap287.G41.Switched
open Finset Real Rounding Gap287.G41.Polynomial
set_option maxHeartbeats 2200000

variable {k R : ℕ} {V : ℝ}

theorem shortCount (vp : 0 < V) (k R : ℕ) :
    ((rows k V R none).card:ℝ) ≤ exp (0.0125*V) * (1+V)^k := by
  let S := Fintype.piFinset fun _ : Fin k => Icc 1 ⌊exp V⌋₊
  let g := fun m : Fin k → ℕ => ∏ i, 1/(m i:ℝ)
  have cap : (∑ m ∈ S, g m) ≤ (1+V)^k := by
    unfold S g
    rw [← prod_univ_sum (fun _ : Fin k => Icc 1 ⌊exp V⌋₊) (fun _ n => 1/(n:ℝ))]
    rw [prod_const,card_univ,Fintype.card_fin]
    exact pow_le_pow_left₀ (by positivity) (harmonicCap vp) _
  have sub : rows k V R none ⊆ S := fun m hm => Fintype.mem_piFinset.mpr (coordinate vp hm)
  have total := (sum_le_sum_of_subset_of_nonneg sub
    (show ∀ m ∈ S, m ∉ rows k V R none → 0 ≤ g m by intro m _ _; unfold g; positivity)).trans cap
  apply le_trans _ (mul_le_mul_of_nonneg_left total (exp_pos _).le)
  rw [mul_sum,show ((rows k V R none).card:ℝ) = ∑ _m ∈ rows k V R none, (1:ℝ) by simp]
  apply sum_le_sum
  intro m hm
  have pos : (0:ℝ) < ↑(∏ i, m i : ℕ) := Nat.cast_pos.mpr
    (Nat.pos_of_ne_zero (rowSquarefree hm).ne_zero)
  have eq : g m = 1/↑(∏ i, m i : ℕ) := by simp only [g,one_div,prod_inv_distrib,Nat.cast_prod]
  rw [eq,← mul_div_assoc,mul_one,one_le_div pos]
  simpa only [reduceCtorEq,if_false] using rowCut hm

private lemma factorUnit (T : ℕ → ℕ → ℕ) (E : Finset ℕ) (n i p : ℕ) (pp : p.Prime) :
    |factor T n i p E| ≤ 1 := by
  have a : (1:ℝ) ≤ p := by exact_mod_cast pp.one_le
  have b : 1/(p:ℝ) ≤ 1 := (div_le_one (zero_lt_one.trans_le a)).mpr a
  have c : 0 ≤ 1/(p:ℝ) := by positivity
  rw [factor,abs_le]
  split <;> constructor <;> linarith

theorem shortPointwise (vp : 0 < V) (el : 19 < log (k:ℝ)) (R : ℕ)
    (T : ℕ → ℕ → ℕ) (E : Finset ℕ) (n : ℕ) :
    |poly k V R T none E n| ≤ exp (0.0125*V)*(1+V)^k := by
  apply le_trans _ (shortCount vp k R)
  rw [poly,show ((rows k V R none).card:ℝ) = ∑ _m ∈ rows k V R none, (1:ℝ) by simp]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro m hm
  obtain ⟨a,b⟩ := rowWeightBound vp el hm
  rw [prod_mul_distrib,abs_mul]
  change |rowWeight V none m| * |∏ i : Fin k, ∏ p ∈ (m i).primeFactors, factor T n i.val p E| ≤ 1
  rw [abs_of_nonneg a,abs_prod]
  apply mul_le_one₀ b (prod_nonneg fun _ _ => abs_nonneg _) _
  apply prod_le_one (fun _ _ => abs_nonneg _)
  intro i _
  rw [abs_prod]
  exact prod_le_one (fun _ _ => abs_nonneg _)
    (fun p hp => factorUnit T E n i.val p (Nat.prime_of_mem_primeFactors hp))

/-- Before the normalizing weight. Any subset of labels can be suppressed. -/
theorem rawSquare (vp : 0 < V) (el : 19 < log (k:ℝ)) (R : ℕ)
    (T : ℕ → ℕ → ℕ) (E : Finset ℕ) (n : ℕ) :
    (poly k V R T none E n)^2 ≤ exp (0.025*V)*(1+V)^(2*k) := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (shortPointwise vp el R T E n) 2
  rw [sq_abs,mul_pow,← pow_mul,Nat.mul_comm k,sq (exp (0.0125*V)),← exp_add,
    show 0.0125*V+0.0125*V = 0.025*V by ring] at h
  exact h

variable {b : Forms} {v M : ℕ} (s : Setup.Genuine b v)
variable (big : Family.threshold (Family.exponent 4083 4079) ≤ M)
include big

theorem unmarkedPointwise (E : Finset ℕ) (n : ℕ) :
    let a := Progression.data M s
    (a.unmarked E n)^2 ≤ exp (0.027*a.v) := by
  have vp := Length.logPower b big
  have el : 19 < log (b.k:ℝ) := by linarith only [(Rate.logs b.size).1]
  apply (rawSquare vp el (Progression.data M s).R b.T E n).trans
  rw [Nat.mul_comm 2,pow_mul]
  apply le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (rowOverhead b big) 2) (exp_pos _).le)
  rw [sq,← exp_add,← exp_add]
  change exp _ ≤ exp (0.027*Length.V b M)
  exact exp_le_exp.mpr (by linarith)

theorem normalizedPointwise (E : Finset ℕ) (n : ℕ) :
    let a := Progression.data M s
    a.test.w * (a.unmarked E n)^2 ≤ exp (-0.971*a.v) := by
  let a := Progression.data M s
  have mp := lowerMass b big s
  have p := (exp_pos _).trans_le mp
  have one : 1 ≤ a.I^b.k := one_le_pow₀ (Ipos b.k a.R (Length.logPower b big))
  have w : a.test.w ≤ 1/exp (0.998*a.v) :=
    one_div_le_one_div_of_le (exp_pos _) (mp.trans (le_mul_of_one_le_right p.le one))
  apply (mul_le_mul w (unmarkedPointwise s big E n) (sq_nonneg _) (by positivity)).trans
  rw [one_div,← exp_neg,← exp_add]
  exact exp_le_exp.mpr (by dsimp only [a]; linarith)

#print axioms shortCount
#print axioms shortPointwise
#print axioms rawSquare
#print axioms unmarkedPointwise
#print axioms normalizedPointwise
end Gap287.G41.Switched
