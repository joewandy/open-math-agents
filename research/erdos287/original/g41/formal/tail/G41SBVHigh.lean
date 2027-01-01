import BombieriVinogradov.Assembly.VaughanMeanValue.TypeIISum
import BombieriVinogradov.Helpers.RealAnalysis.QuadraticCumulativeTail

/-! A bilinear block of the ordered switched product. The cutoff remains
inside the maximal primitive-character large sieve. -/
noncomputable section
namespace Gap287.G41.SBV
open Finset Real BombieriVinogradov.VaughanMeanValue BombieriVinogradov.LargeSieve
open scoped Classical
set_option maxHeartbeats 2600000

private lemma energy {a : ℕ → ℂ} {c : ℝ} (hc : 0 ≤ c) (ha : ∀ m, ‖a m‖ ≤ c)
    (M d : ℕ) :
    √(36 * ((M:ℝ) + (d:ℝ)^2) * positiveCoefficientMass a M) ≤
      6 * c * ((M:ℝ) + √(M:ℝ) * d) := by
  have mass : positiveCoefficientMass a M ≤ (M:ℝ) * c^2 := by
    rw [positiveCoefficientMass_eq_coefficientMass,coefficientMass]
    refine (sum_le_sum (s := Icc 1 M) (fun m _ =>
      pow_le_pow_left₀ (norm_nonneg (a m)) (ha m) 2)).trans_eq ?_
    simp
  rw [Real.sqrt_le_left (by positivity)]
  apply (mul_le_mul_of_nonneg_left mass
    (show 0 ≤ 36 * ((M:ℝ) + (d:ℝ)^2) by positivity)).trans
  have hm := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) M)
  have h : 0 ≤ 72*c^2*M*√(M:ℝ)*d := by positivity
  linear_combination h - 36*c^2*(d:ℝ)^2*hm

def highNorm (X M N : ℕ) (a b : ℕ → ℂ) (d : ℕ) : ℝ :=
  ∑ χ ∈ primitiveCharacters d, maximalBilinearNorm a b M N X χ

theorem maxNonneg (X M N : ℕ) (a b : ℕ → ℂ) {d : ℕ} (χ : DirichletCharacter ℂ d) :
    0 ≤ maximalBilinearNorm a b M N X χ :=
  (norm_nonneg _).trans (le_sup'
    (fun t => ‖restrictedBilinearCharacterSum a b M N t d χ‖)
    (mem_range.mpr (Nat.lt_succ_self X)))

private lemma boxUpper {x M N R : ℝ} (xp : 0 ≤ x) (rp : 0 < R)
    (mp : R^2 ≤ M) (np : R^2 ≤ N) (mn : M*N ≤ 2*x) (u : ℝ) (up : 0 ≤ u) :
    (M+√M*u)*(N+√N*u) ≤ 2*x + (4*x/R)*u + 2*√x*u^2 := by
  have m := (sq_nonneg R).trans mp
  have n := (sq_nonneg R).trans np
  have m1 : R ≤ √M := (Real.le_sqrt rp.le m).mpr mp
  have n1 : R ≤ √N := (Real.le_sqrt rp.le n).mpr np
  have b : M*√N + N*√M ≤ 4*x/R := by
    rw [le_div_iff₀ rp]
    have h : M*√N*R ≤ M*N := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left n1 (sqrt_nonneg _)).trans_eq
          (Real.mul_self_sqrt n)) m
    have k : N*√M*R ≤ N*M := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left m1 (sqrt_nonneg _)).trans_eq
          (Real.mul_self_sqrt m)) n
    linarith only [h,k,mn]
  have c : √M*√N ≤ 2*√x := by
    rw [← sqrt_mul m,sqrt_le_left (by positivity),mul_pow,sq_sqrt xp]
    linarith only [mn,xp]
  linear_combination mn + u*b + u^2*c

variable {x : ℝ} {X M N Q R : ℕ} {a b : ℕ → ℂ}

/-- The cumulative estimate has just three powers of the conductor.
The all-zero cases need no division by the lengths of either box. -/
private theorem cumulative (Xl : 2 ≤ X) (xp : 0 ≤ x) (rp : 1 ≤ R)
    (mp : (R:ℝ)^2 ≤ M) (np : (R:ℝ)^2 ≤ N) (mn : (M:ℝ)*N ≤ 2*x)
    (ac : ∀ m, ‖a m‖ ≤ 1) (bc : ∀ m, ‖b m‖ ≤ 10^16)
    (j : ℕ) (jp : 1 ≤ j) :
    ∑ d ∈ Icc 1 j, ((d:ℝ)/d.totient)*highNorm X M N a b d ≤
      ((16 + 4*log ((X:ℝ)+1))*36*10^16) *
        (2*x + (4*x/R)*j + 2*√x*(j:ℝ)^2) := by
  have lp : 0 ≤ log ((X:ℝ)+1) := log_nonneg (by simp)
  apply (weightedMaximalBilinear_le_cutoffFactor X M N j a b Xl jp).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul (energy zero_le_one ac M j)
    (energy (by norm_num) bc N j) (sqrt_nonneg _) (by positivity))
    (show (0:ℝ) ≤ 16 + 4*log ((X:ℝ)+1) by positivity)).trans
  have rpos : (0:ℝ) < R := Nat.cast_pos.mpr rp
  have h := boxUpper xp rpos mp np mn (j:ℝ) (by positivity)
  convert mul_le_mul_of_nonneg_left h
    (show (0:ℝ) ≤ (16 + 4*log ((X:ℝ)+1))*36*10^16 by positivity) using 1
  ring

theorem highBlock (Xl : 2 ≤ X) (Xu : (X:ℝ) ≤ x)
    (rp : 1 ≤ R) (rq : R ≤ Q) (qx : (Q:ℝ) ≤ x)
    (qr : (Q:ℝ)^2*(R:ℝ)^2 ≤ x)
    (mp : (R:ℝ)^2 ≤ M) (np : (R:ℝ)^2 ≤ N) (mn : (M:ℝ)*N ≤ 2*x)
    (ac : ∀ m, ‖a m‖ ≤ 1) (bc : ∀ m, ‖b m‖ ≤ 10^16) :
    ∑ d ∈ Ioc R Q, highNorm X M N a b d / (d.totient:ℝ) ≤
      10^22 * (2+log x)^2*x/R := by
  have xp : 1 ≤ x := le_trans (show (1:ℝ) ≤ X by exact_mod_cast Nat.le_trans (by decide : 1 ≤ 2) Xl) Xu
  have rpos : (0:ℝ) < R := Nat.cast_pos.mpr rp
  have qpos : (0:ℝ) < Q := Nat.cast_pos.mpr (rp.trans rq)
  have lp : 0 ≤ log ((X:ℝ)+1) := log_nonneg (by simp)
  have lx := log_nonneg xp
  let F := fun d : ℕ => ((d:ℝ)/d.totient)*highNorm X M N a b d
  have fn (d : ℕ) : 0 ≤ F d := mul_nonneg (by positivity)
    (sum_nonneg fun χ _ => maxNonneg X M N a b χ)
  have z := BombieriVinogradov.RealAnalysis.sum_Ioc_div_le_of_scaled_quadratic_partial_sums
    F ((16 + 4*log ((X:ℝ)+1))*36*10^16) (2*x) (4*x/R) (2*√x)
    (by positivity) (by positivity) (by positivity) (by positivity) fn rp rq
    (fun j jp _ => cumulative Xl (by linarith only [xp]) rp mp np mn ac bc j jp)
  have eq : (∑ d ∈ Ioc R Q, highNorm X M N a b d / (d.totient:ℝ)) =
      ∑ d ∈ Ioc R Q, F d / (d:ℝ) := by
    apply sum_congr rfl
    intro d hd
    have dp : (0:ℝ) < d := Nat.cast_pos.mpr (Nat.lt_trans rp (mem_Ioc.mp hd).1)
    unfold F
    field_simp
  rw [eq]
  apply z.trans
  have upper : log ((X:ℝ)+1) ≤ 2 + log x := by
    apply (log_le_log (by positivity) (show (X:ℝ)+1 ≤ 2*x by linarith only [xp,Xu])).trans
    rw [log_mul (by norm_num) (by positivity)]
    exact add_le_add_left (log_le_self (by norm_num : (0:ℝ) ≤ 2)) _
  have qrl : (Q:ℝ)*R ≤ √x :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr (by rwa [mul_pow])
  have last : √x*Q ≤ x/R := by
    rw [le_div_iff₀ rpos,mul_assoc]
    exact (mul_le_mul_of_nonneg_left qrl (sqrt_nonneg _)).trans_eq
      (Real.mul_self_sqrt (by positivity))
  have left : 16 + 4*log ((X:ℝ)+1) ≤ 12*(2+log x) := by linarith only [upper,lx]
  have right : 2*(2*x)/R+(4*x/R)*(2+log (Q:ℝ))+2*(2*√x)*Q ≤
      8*(2+log x)*(x/R) := by
    have ql := log_le_log qpos qx
    linear_combination 4*last + (4*(x/R))*ql + (4*(x/R))*lx
  apply (mul_le_mul_of_nonneg_left right
    (show 0 ≤ (16 + 4*log ((X:ℝ)+1))*36*10^16 by positivity)).trans
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right left (by norm_num : (0:ℝ) ≤ 36))
      (by norm_num : (0:ℝ) ≤ 10^16)) (show 0 ≤ 8*(2+log x)*(x/R) by positivity)).trans
  have pos : 0 ≤ (2+log x)^2 * (x/R) := by positivity
  convert mul_le_mul_of_nonneg_right
    (show (12:ℝ)*36*10^16*8 ≤ 10^22 by norm_num) pos using 1 <;> ring

#print axioms highBlock
end Gap287.G41.SBV
