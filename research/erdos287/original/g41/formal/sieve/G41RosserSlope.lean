import G41RosserSeries

/-! The growth coefficient of the lag-n+1 recurrence is squeezed between
finite truncations and the full exponential. -/
noncomputable section
namespace Gap287.G41.Rosser
open Finset Real Filter
open scoped Topology
set_option maxHeartbeats 2200000

theorem lagUpper (n m : ℕ) :
    discrete n m ≤ exp (((n:ℝ)+1)⁻¹)*discrete (n+1) m := by
  rw [changeLag n (le_refl m)]
  apply le_trans _ (mul_le_mul_of_nonneg_right (termBound n (m+1)) (discretePos ..).le)
  rw [sum_mul]
  apply sum_le_sum
  intro j _
  rw [slice,← extendedNat (n+1) m]
  exact mul_le_mul_of_nonneg_left (extendedMono _ (sub_le_self _ (by positivity))) (termPos ..)

theorem lagLower (n m J : ℕ) :
    (∑ j ∈ range J, term n j)*discrete (n+1) m ≤ discrete n (m+J*(n+1)) := by
  let M := m+J*(n+1)
  have big : J ≤ M := by
    unfold M
    exact (le_mul_of_one_le_right (Nat.zero_le _) (by omega : 1 ≤ n+1)).trans
      (Nat.le_add_left ..)
  rw [changeLag n (le_refl M),sum_mul]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ_of_le big)) ?_)
  · apply sum_le_sum
    intro j hj
    have lt := mem_range.mp hj
    rw [slice,← extendedNat (n+1) m]
    apply mul_le_mul_of_nonneg_left _ (termPos n j)
    apply extendedMono
    unfold M
    have t : j*(n+1) ≤ J*(n+1) := Nat.mul_le_mul_right _ lt.le
    push_cast
    have cmp : (j:ℤ)*((n:ℤ)+1) ≤ (J:ℤ)*((n:ℤ)+1) := by exact_mod_cast t
    omega
  exact fun j _ _ => mul_nonneg (termPos n j) (extendedNonneg ..)

theorem harmonicExp (n : ℕ) :
    exp (harmonic (n+1)) = exp (harmonic n) * exp (((n:ℝ)+1)⁻¹) := by
  rw [harmonic_succ,Rat.cast_add,Rat.cast_inv,Rat.cast_natCast,Nat.cast_succ,exp_add]

theorem lowerSlope (n m : ℕ) :
    (m:ℝ)+1 ≤ exp (harmonic n)*discrete n m := by
  induction n with
  | zero => simp [noDelay]
  | succ n ih =>
    rw [harmonicExp,mul_assoc]
    exact ih.trans (mul_le_mul_of_nonneg_left (lagUpper n m) (exp_pos _).le)

theorem boundedGrowth {a b : ℝ} (h : ∀ m : ℕ, a*m ≤ b) : a ≤ 0 := by
  by_contra! pos
  obtain ⟨m,lt⟩ := exists_nat_gt (b/a)
  rw [div_lt_iff₀ pos,mul_comm] at lt
  exact lt.not_ge (h m)

def slope (n : ℕ) (a : ℝ) : Prop :=
  ∃ (M : ℕ) (b : ℝ), ∀ m : ℕ, a*m ≤ discrete n (m+M)+b

theorem slope.pass {n : ℕ} {a : ℝ} (p : slope (n+1) a) (J : ℕ) :
    slope n (a*∑ j ∈ range J, term n j) := by
  obtain ⟨M,b,t⟩ := p
  let B := ∑ j ∈ range J, term n j
  have bp : 0 ≤ B := sum_nonneg fun _ _ => termPos ..
  refine ⟨M+J*(n+1),B*b,fun m => ?_⟩
  rw [← Nat.add_assoc]
  unfold B
  linarith only [mul_le_mul_of_nonneg_left (t m) bp,lagLower n (m+M) J]

theorem upperSlope {n : ℕ} {a : ℝ} (p : slope n a) : a*exp (harmonic n) ≤ 1 := by
  induction n generalizing a with
  | zero =>
    obtain ⟨M,b,t⟩ := p
    have h (m : ℕ) : (a-1)*m ≤ (M:ℝ)+1+b := by
      have r := t m
      rw [noDelay,Nat.cast_add] at r
      linarith only [r]
    simpa only [harmonic_zero,Rat.cast_zero,exp_zero,mul_one] using sub_nonpos.mp (boundedGrowth h)
  | succ n ih =>
    rw [harmonicExp,mul_comm (exp (harmonic n)),← mul_assoc]
    apply le_of_tendsto (((termLimit n).const_mul a).mul_const _)
    exact Eventually.of_forall fun J => ih (p.pass J)

#print axioms lagUpper
#print axioms lagLower
#print axioms harmonicExp
#print axioms lowerSlope
#print axioms boundedGrowth
#print axioms slope.pass
#print axioms upperSlope
end Gap287.G41.Rosser
