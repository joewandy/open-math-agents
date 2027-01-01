import Erdos287.MangoldtPerron
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Algebra.BigOperators.Module

/-! A nonprincipal character on an actual integer interval of primes.
Use the pinned power saving on Λ, remove higher powers with Chebyshev,
then use a finite Abel transformation with the exact 1/log weight. -/
noncomputable section
namespace Gap287.G41.HB.PrimeCore
open Finset Real
open scoped Classical ArithmeticFunction
set_option maxHeartbeats 2000000

variable {m n q d : ℕ} {x : ℝ}

def theta (n : ℕ) : ℝ := if n.Prime then log n else 0
def weight (n : ℕ) : ℝ := 1/log n
def entry (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ := theta n • χ n
def envelope (z : ℝ) := (10:ℝ)^13 * z^(31/32:ℝ) * (1+log z)^2

private lemma theta_le (n : ℕ) : 0 ≤ Λ n - theta n := by
  unfold theta
  split
  · rename_i p
    rw [ArithmeticFunction.vonMangoldt_apply_prime p,sub_self]
  rw [sub_zero]
  exact ArithmeticFunction.vonMangoldt_nonneg

theorem power_cost (χ : DirichletCharacter ℂ q) (hn : 1 ≤ (n:ℝ)) :
    ‖(∑ i ∈ Icc 1 n, χ i * (Λ i:ℂ)) - ∑ i ∈ range (n+1), entry χ i‖ ≤
      2*√(n:ℝ)*log n := by
  have e : (∑ i ∈ Icc 1 n, χ i * (Λ i:ℂ)) =
      ∑ i ∈ Icc 0 n, χ i * (Λ i:ℂ) := by
    apply sum_subset (Icc_subset_Icc (by decide : 0 ≤ 1) le_rfl)
    intro i hi h
    simp only [mem_Icc] at hi h
    have z : i = 0 := by omega
    simp [z]
  rw [e,Nat.range_succ_eq_Icc_zero,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (Chebyshev.psi_sub_theta_le hn)
  rw [Chebyshev.psi_eq_sum_Icc,Chebyshev.theta_eq_sum_Icc,Nat.floor_natCast,
    sum_filter,← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  change ‖χ i * (Λ i:ℂ) - entry χ i‖ ≤ Λ i - theta i
  rw [entry,Complex.real_smul,mul_comm (theta i:ℂ),← mul_sub,← Complex.ofReal_sub,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (theta_le i)]
  exact mul_le_of_le_one_left (theta_le i) (χ.norm_le_one _)

theorem envelope_mono {y z : ℝ} (hy : 1 ≤ y) (hz : y ≤ z) : envelope y ≤ envelope z := by
  have yp := zero_lt_one.trans_le hy
  have ly := log_nonneg hy
  have zp := yp.trans_le hz
  have lz := log_nonneg (hy.trans hz)
  unfold envelope
  gcongr

theorem theta_bound [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hn : exp 128 ≤ (n:ℝ)) (hq : (q:ℝ) ≤ n) :
    ‖∑ i ∈ range (n+1), entry χ i‖ ≤ envelope n := by
  have n1 := (one_le_exp (by norm_num : (0:ℝ) ≤ 128)).trans hn
  have ψ := Erdos287.MangoldtPerron.mangoldt_partialSum_bound χ hn hq
  rw [ite_eq_right hχ,sub_zero,Nat.floor_natCast] at ψ
  have h := norm_le_norm_sub_add (∑ i ∈ range (n+1), entry χ i)
    (∑ i ∈ Icc 1 n, χ i * (Λ i:ℂ))
  rw [norm_sub_rev] at h
  have hy := log_nonneg n1
  have hsq : √(n:ℝ) ≤ (n:ℝ)^(31/32:ℝ) := by
    rw [sqrt_eq_rpow]
    exact rpow_le_rpow_of_exponent_le n1 (by norm_num)
  have hl : log n ≤ (1+log n)^2 := by nlinarith only [hy,sq_nonneg (log n)]
  have power := mul_le_mul (mul_le_mul_of_nonneg_left hsq (by norm_num : (0:ℝ) ≤ 2))
    hl hy (by positivity)
  apply (h.trans (add_le_add ((power_cost χ n1).trans power) ψ)).trans
  unfold envelope
  rw [← add_mul,← add_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)

private lemma weight_facts (mp : 0 < (m:ℝ)) (ml : 1 ≤ log m) {i : ℕ} (mi : m ≤ i) :
    0 ≤ weight i ∧ weight i ≤ 1 ∧ weight (i+1) ≤ weight i := by
  have a : (m:ℝ) ≤ i := by exact_mod_cast mi
  have h := ml.trans (log_le_log mp a)
  have p := zero_lt_one.trans_le h
  exact ⟨div_nonneg zero_le_one p.le,
    (one_div_le_one_div_of_le zero_lt_one h).trans (by norm_num),
    one_div_le_one_div_of_le p (log_le_log (mp.trans_le a) (by simp))⟩

private lemma abel (χ : DirichletCharacter ℂ q) (lt : m < n)
    (mp : 0 < (m:ℝ)) (ml : 1 ≤ log m) {B : ℝ}
    (h : ∀ i ∈ Icc m n, ‖∑ r ∈ range (i+1), entry χ r‖ ≤ B) :
    ‖∑ i ∈ (Ioc m n).filter Nat.Prime, χ i‖ ≤ 2*B := by
  have bp := (norm_nonneg _).trans (h n (mem_Icc.mpr ⟨lt.le,le_rfl⟩))
  have eq : (∑ i ∈ (Ioc m n).filter Nat.Prime, χ i) =
      ∑ i ∈ Ioc m n, weight i • entry χ i := by
    rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases pr : i.Prime
    · have p := log_pos (show (1:ℝ) < i by exact_mod_cast pr.one_lt)
      rw [ite_eq_left pr,weight,entry,theta,ite_eq_left pr,smul_smul,
        one_div_mul_cancel p.ne',one_smul]
    simp [pr,entry,theta]
  have tel : ∑ i ∈ Ioc m (n-1), (weight i - weight (i+1)) =
      weight (m+1) - weight n := by
    have e : Ioc m (n-1) = Ico (m+1) n := by
      ext i
      simp only [mem_Ioc,mem_Ico]
      omega
    rw [e,sum_sub_distrib,← neg_sub,← sum_sub_distrib,sum_Ico_sub weight lt,neg_sub]
  have step (i : ℕ) (hi : i ∈ Icc m n) (j : ℕ) (mj : m ≤ j) :
      ‖weight j • ∑ r ∈ range (i+1), entry χ r‖ ≤ weight j * B := by
    have w := (weight_facts mp ml mj).1
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg w]
    exact mul_le_mul_of_nonneg_left (h i hi) w
  rw [eq,sum_Ioc_by_parts weight (entry χ) lt]
  apply (norm_sub_le ..).trans
  calc
    _ ≤ weight n * B + weight (m+1) * B +
        ∑ i ∈ Ioc m (n-1), (weight i - weight (i+1)) * B := by
      refine add_le_add ((norm_sub_le ..).trans (add_le_add
        (step n (mem_Icc.mpr ⟨lt.le,le_rfl⟩) n lt.le)
        (step m (mem_Icc.mpr ⟨le_rfl,lt.le⟩) (m+1) (Nat.le_succ _)))) ?_
      apply (norm_sum_le _ _).trans
      refine sum_le_sum fun i hi => ?_
      obtain ⟨l,u⟩ := mem_Ioc.mp hi
      have w := (weight_facts mp ml l.le).2.2
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr w),neg_sub]
      exact mul_le_mul_of_nonneg_left (h i (mem_Icc.mpr ⟨l.le,by omega⟩)) (sub_nonneg.mpr w)
    _ = 2 * (weight (m+1) * B) := by rw [← sum_mul,tel]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left bp (weight_facts mp ml (Nat.le_succ _)).2.1) (by norm_num)

theorem interval [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hm : exp 128 ≤ (m:ℝ)) (hq : (q:ℝ) ≤ m) (lt : m < n) :
    ‖∑ i ∈ (Ioc m n).filter Nat.Prime, χ i‖ ≤ 2*envelope n := by
  have mp := (exp_pos _).trans_le hm
  have ml : 1 ≤ log m := (by norm_num : (1:ℝ) ≤ 128).trans ((le_log_iff_exp_le mp).mpr hm)
  refine abel χ lt mp ml fun i hi => ?_
  obtain ⟨l,u⟩ := mem_Icc.mp hi
  have a : (m:ℝ) ≤ i := Nat.cast_le.mpr l
  exact (theta_bound χ hχ (hm.trans a) (hq.trans a)).trans
    (envelope_mono (((one_le_exp (by norm_num : (0:ℝ) ≤ 128)).trans hm).trans a)
      (Nat.cast_le.mpr u))

theorem mask (χ : DirichletCharacter ℂ q) (m n : ℕ) (hd : 1 ≤ d) :
    ‖∑ i ∈ (Ioc m n).filter Nat.Prime, (if i.Coprime d then (1:ℂ) else 0)*χ i‖ ≤
      ‖∑ i ∈ (Ioc m n).filter Nat.Prime, χ i‖ + (d.divisors.card:ℝ) := by
  let P := (Ioc m n).filter Nat.Prime
  let S := P.filter fun i => ¬ i.Coprime d
  have sub : S ⊆ d.divisors := by
    intro i hi
    obtain ⟨hp,e⟩ := mem_filter.mp hi
    have h := (mem_filter.mp hp).2
    exact Nat.mem_divisors.mpr ⟨Classical.byContradiction fun g => e (h.coprime_iff_not_dvd.mpr g),Nat.ne_of_gt hd⟩
  have e : (∑ i ∈ P, (if i.Coprime d then (1:ℂ) else 0)*χ i) =
      (∑ i ∈ P, χ i) - ∑ i ∈ S, χ i := by
    unfold S
    conv_rhs => rhs; rw [sum_filter]
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i.Coprime d <;> simp [hi]
  rw [e]
  apply (norm_sub_le ..).trans
  apply add_le_add_right
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i ∈ S, (1:ℝ) := sum_le_sum fun i _ => χ.norm_le_one _
    _ = (S.card:ℝ) := by simp
    _ ≤ _ := Nat.cast_le.mpr (card_le_card sub)

#print axioms power_cost
#print axioms theta_bound
#print axioms interval
#print axioms mask
end Gap287.G41.HB.PrimeCore
end
