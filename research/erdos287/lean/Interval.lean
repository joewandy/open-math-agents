import Energy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.BigOperators.Intervals

/-! Endpoint, span and harmonic estimates on the central interval.
A site contributes N/i and the full family of pins may include
the two endpoints in addition to the short sites. -/

noncomputable section
namespace Gap287.G23.Gibbs
open Finset Real

def siteSum (N : ℝ) := Frame.total (fun i : ℕ => N/i)

structure Central (N : ℝ) (m b : ℕ) : Prop where
  positive : 0 < N
  large : 4800 ≤ log N
  start : 0 < m
  ordered : m ≤ b
  left : 0.99*N ≤ b
  right : (b:ℝ) ≤ N
  low : 1.04 ≤ log ((b:ℝ)/m)
  high : log ((b:ℝ)/m) ≤ 1.92

variable {N : ℝ} {m b : ℕ}

private theorem log_rise {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log y-log x ≤ (y-x)/x := by
  rw [← log_div hy.ne' hx.ne']
  exact (log_le_sub_one_of_pos (div_pos hy hx)).trans (le_of_eq (by field_simp))

theorem harmonic (pos : 0 < m) (le : m ≤ b) :
    log ((b:ℝ)/m) ≤ ∑ i ∈ Icc m b, 1/(i:ℝ) ∧
      (∑ i ∈ Icc m b, 1/(i:ℝ)) ≤ log ((b:ℝ)/m) + 1/m := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast pos
  have hb : 0 < (b:ℝ) := by exact_mod_cast pos.trans_le le
  rw [log_div hb.ne' hp.ne']
  have step (i : ℕ) (hi : 0 < i) :
      log ((i+1:ℕ):ℝ) - log i ≤ 1/(i:ℝ) ∧
      1/((i+1:ℕ):ℝ) ≤ log ((i+1:ℕ):ℝ)-log i := by
    have h : 0 < (i:ℝ) := by exact_mod_cast hi
    have p : 0 < (i:ℝ)+1 := by positivity
    rw [Nat.cast_succ]
    have a := log_rise h p
    have c := log_rise p h
    rw [add_sub_cancel_left] at a
    rw [show (i:ℝ)-(i+1) = -1 by ring,neg_div] at c
    exact ⟨a,by linarith⟩
  have stronger : log ((b+1:ℕ):ℝ)-log m ≤ ∑ i ∈ Icc m b, 1/(i:ℝ) ∧
      (∑ i ∈ Icc m b, 1/(i:ℝ)) ≤ log b-log m + 1/m := by
    induction b, le using Nat.le_induction with
    | base => rw [Icc_self,sum_singleton,sub_self,zero_add]; exact ⟨(step m pos).1,le_rfl⟩
    | succ n hn ih =>
      rw [sum_Icc_succ_top (by omega)]
      have p := pos.trans_le hn
      have h := ih (by exact_mod_cast p)
      have l := (step (n+1) (by omega)).1
      have r := (step n p).2
      constructor <;> linarith
  have mono := log_le_log hb (by exact_mod_cast Nat.le_succ b : (b:ℝ) ≤ ((b+1:ℕ):ℝ))
  exact ⟨by linarith,stronger.2⟩

namespace Central

variable (c : Central N m b)
include c

theorem scale : 10^6 ≤ N := by
  have bound : log ((10:ℝ)^6) ≤ log N := by
    rw [log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith [c.large,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]
  exact (log_le_log_iff (by positivity) c.positive).mp bound

theorem sites : 50 ≤ m ∧ N ≤ 8*m ∧ 0.618*N ≤ (Icc m b).card := by
  have mp : 0 < (m:ℝ) := by exact_mod_cast c.start
  have bp : 0 < (b:ℝ) := by exact_mod_cast c.start.trans_le c.ordered
  have ratio := div_pos bp mp
  have lower : (2.8:ℝ) ≤ (b:ℝ)/m := by
    apply le_trans _ ((le_log_iff_exp_le ratio).mp c.low)
    rw [show (1.04:ℝ)=1+0.04 by norm_num,exp_add]
    have p := mul_le_mul exp_one_gt_d9.le (add_one_le_exp 0.04) (by norm_num) (exp_pos _).le
    linarith
  have upper : (b:ℝ)/m ≤ 7.5 := by
    refine ((log_le_iff_le_exp ratio).mp (c.high.trans (by norm_num : (1.92:ℝ) ≤ 2))).trans ?_
    rw [show exp 2 = exp 1^2 by simp]
    exact (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 2).trans (by norm_num)
  have h := (le_div_iff₀ mp).mp lower
  have g := (div_le_iff₀ mp).mp upper
  have big : N ≤ 8*m := by linarith [c.left]
  have m50 : 50 ≤ (m:ℝ) := by linarith [c.scale]
  refine ⟨by exact_mod_cast m50,big,?_⟩
  rw [Nat.card_Icc,Nat.cast_sub (by have := c.ordered; omega),Nat.cast_add,Nat.cast_one]
  linarith [c.left,c.right,c.positive]

theorem full :
    N*log ((b:ℝ)/m) ≤ siteSum N (Icc m b) ∧
      siteSum N (Icc m b) ≤ N*log ((b:ℝ)/m)+8 := by
  have eq : siteSum N (Icc m b) = N*∑ i ∈ Icc m b, 1/(i:ℝ) := by
    simp only [siteSum,Frame.total,mul_sum,← mul_div_assoc,mul_one]
  obtain ⟨l,u⟩ := harmonic c.start c.ordered
  have h := mul_le_mul_of_nonneg_left u c.positive.le
  have step : N/(m:ℝ) ≤ 8 := (div_le_iff₀ (by exact_mod_cast c.start : 0 < (m:ℝ))).mpr
    c.sites.2.1
  rw [mul_add,← mul_div_assoc,mul_one] at h
  rw [eq]
  exact ⟨mul_le_mul_of_nonneg_left l c.positive.le,by linarith⟩

theorem contribution {i : ℕ} (hi : i ∈ Icc m b) :
    1 ≤ N/i ∧ N/i ≤ 8 := by
  obtain ⟨l,u⟩ := mem_Icc.mp hi
  have p : 0 < (i:ℝ) := by exact_mod_cast c.start.trans_le l
  have il : (m:ℝ) ≤ i := by exact_mod_cast l
  have iu : (i:ℝ) ≤ b := by exact_mod_cast u
  rw [le_div_iff₀ p,div_le_iff₀ p]
  constructor <;> linarith [c.sites.2.1,c.right]

theorem pins {H Z : Finset ℕ} (cover : H ⊆ Z ∪ {m,b}) :
    siteSum N H ≤ siteSum N Z + 16 := by
  have nn (i : ℕ) : 0 ≤ N/i := div_nonneg c.positive.le (Nat.cast_nonneg _)
  apply (Frame.total_mono nn cover).trans
  apply (Frame.union_total nn _ _).trans
  have hp : ({m,b} : Finset ℕ).card ≤ 2 := by
    by_cases h : m=b
    · simp [h]
    · simp [h]
  have bound (i : ℕ) (hi : i ∈ ({m,b}:Finset ℕ)) : N/i ≤ 8 := by
    rcases mem_insert.mp hi with e|e
    · exact (c.contribution (e.symm ▸ mem_Icc.mpr ⟨le_rfl,c.ordered⟩)).2
    have e' := mem_singleton.mp e
    exact (c.contribution (e'.symm ▸ mem_Icc.mpr ⟨c.ordered,le_rfl⟩)).2
  apply add_le_add le_rfl
  apply (sum_le_sum bound).trans
  rw [sum_const,nsmul_eq_mul]
  have small : (({m,b}:Finset ℕ).card:ℝ) ≤ 2 := by exact_mod_cast hp
  linarith

#print axioms scale
#print axioms sites
#print axioms full
#print axioms contribution
#print axioms pins
end Central
#print axioms harmonic
end Gap287.G23.Gibbs
