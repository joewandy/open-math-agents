import G41EndpointInput
import G41MarkHeight

/-! Each residue class loses at most the global contribution of higher
prime powers. This contribution is charged once for every modulus. -/
noncomputable section
namespace Gap287.G41.Endpoint
open Finset Real Marked
open ArithmeticFunction (vonMangoldt vonMangoldt_apply_prime vonMangoldt_nonneg)
set_option maxHeartbeats 1800000

variable {x : ℝ} {k : ℕ}

private lemma delta (n : ℕ) : 0 ≤ vonMangoldt n - theta n := by
  unfold theta
  split
  · rename_i p
    simp [vonMangoldt_apply_prime p]
  rw [sub_zero]
  exact vonMangoldt_nonneg

theorem powers (hx : 1 ≤ x) (q a : ℕ) :
    |prior vonMangoldt q a x - prior theta q a x| ≤ 2*√x*log x := by
  have full : Chebyshev.psi x - Chebyshev.theta x =
      ∑ n ∈ Icc 0 ⌊x⌋₊, (vonMangoldt n - theta n) := by
    simp only [Chebyshev.psi_eq_sum_Icc,Chebyshev.theta_eq_sum_Icc,sum_filter,
      ← sum_sub_distrib,theta]
  have sub : classSet q a x ⊆ Icc 0 ⌊x⌋₊ := by
    intro n hn
    exact mem_Icc.mpr ⟨Nat.zero_le _,(mem_Icc.mp (mem_filter.mp hn).1).2⟩
  unfold prior
  rw [← sum_sub_distrib,abs_of_nonneg (sum_nonneg fun n _ => delta n)]
  apply le_trans _ (Chebyshev.psi_sub_theta_le hx)
  rw [full]
  exact sum_le_sum_of_subset_of_nonneg sub fun n _ _ => delta n

private lemma count (x : ℝ) :
    ((moduli 1 x).card:ℝ) ≤ exp (0.4995 * log x) := by
  apply (Nat.le_floor_iff (exp_pos _).le).mp
  unfold moduli
  exact (card_filter_le ..).trans (by rw [Nat.card_Icc]; omega)

private lemma charge (xp : 0 < x) (lp : 1 ≤ log x) :
    ((moduli 1 x).card:ℝ) * (2*√x*log x) ≤
      10000000000000 * (1+log x)^8 * x^(1-0.0005:ℝ) := by
  have l := zero_lt_one.trans_le lp
  have g : 1+log x ≤ (1+log x)^8 :=
    le_self_pow₀ (by linarith only [lp]) (by decide : (8:ℕ) ≠ 0)
  calc
    _ ≤ exp (0.4995 * log x) * (2*√x*log x) :=
      mul_le_mul_of_nonneg_right (count x) (by positivity)
    _ = 2*log x * x^(1-0.0005:ℝ) := by
      rw [sqrt_eq_rpow,show (1-0.0005:ℝ) = 0.4995 + 1/2 by norm_num,rpow_add xp,
        rpow_def_of_pos xp 0.4995,mul_comm (log x) 0.4995]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [lp,g]) (by positivity)

theorem primes (h : Height k (log x)) (xp : 0 < x) (src : Input x) :
    ∃ F : ℕ → ℝ, Controls 1 x theta F ∧
      ∑ q ∈ moduli 1 x, F q ≤ 20000000000000 * (1+log x)^8 * x^(1-0.0005:ℝ) := by
  obtain ⟨E,c,b⟩ := src
  have lp := zero_lt_one.trans_le h.vp
  have hx : 1 ≤ x := (log_nonneg_iff xp).mp lp.le
  refine ⟨fun q => E q + 2*√x*log x,?_,?_⟩
  · intro q hq
    refine ⟨add_nonneg (c q hq).1 (by positivity),?_⟩
    intro a cop
    rw [show prior theta q a x - x/(q.totient:ℝ) =
      (prior vonMangoldt q a x - x/(q.totient:ℝ)) -
      (prior vonMangoldt q a x - prior theta q a x) by ring]
    exact (abs_sub ..).trans (add_le_add ((c q hq).2 a cop) (powers hx q a))
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  linarith only [b,charge xp h.vp]

#print axioms powers
#print axioms primes
end Gap287.G41.Endpoint
