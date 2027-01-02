import G41Model
import Mathlib.NumberTheory.Harmonic.Bounds

/-! Every individual row, including one with a long coordinate, has
product at most exp(.4865 V). A harmonic count pays for all choices. -/
noncomputable section
namespace Gap287.G41.Rounding
open Finset Real Gap287.G41.Polynomial
open scoped Classical
set_option maxHeartbeats 1700000

variable {k R : ℕ} {V : ℝ} {l : Option ℕ} {m : Fin k → ℕ}

theorem coordinate (vp : 0 < V) (hm : m ∈ rows k V R l) (i : Fin k) :
    m i ∈ Icc 1 ⌊exp V⌋₊ := by
  have h := rowAt hm i
  rw [mem_Icc]
  split at h
  · obtain ⟨lo,up⟩ := mem_Ioc.mp h
    exact ⟨by omega,up.trans (Nat.floor_mono (exp_le_exp.mpr (by linarith)))⟩
  obtain ⟨lo,up⟩ := mem_Icc.mp h
  exact ⟨lo,up.trans (Nat.floor_mono (exp_le_exp.mpr (by unfold Rate.cut;linarith)))⟩

theorem longProduct (vp : 0 < V) (hm : m ∈ rows k V R l) :
    ((∏ i, if l = some i.val then m i else 1 : ℕ):ℝ) ≤ exp (0.474*V) := by
  by_cases used : ∃ i : Fin k, l = some i.val
  · obtain ⟨i,hi⟩ := used
    have h : m i ∈ extended V := by simpa only [hi,if_true] using rowAt hm i
    rw [prod_eq_single_of_mem i (mem_univ i) ?_,if_pos hi]
    · exact (Nat.cast_le.mpr (mem_Ioc.mp h).2).trans (Nat.floor_le (exp_pos _).le)
    intro j _ ne
    exact if_neg (fun e => ne (Fin.ext (Option.some.inj (e.symm.trans hi))))
  have miss : ∀ i : Fin k, l ≠ some i.val := fun i h => used ⟨i,h⟩
  simp only [if_neg (miss _),prod_const_one,Nat.cast_one]
  exact one_le_exp_iff.mpr (by positivity)

theorem rowProduct (vp : 0 < V) (hm : m ∈ rows k V R l) :
    ((∏ i, m i : ℕ):ℝ) ≤ exp (0.4865*V) := by
  have a := mul_le_mul (rowCut hm) (longProduct vp hm) (by positivity) (exp_pos _).le
  have exactSize :
      (∏ i, if l = some i.val then 1 else m i) *
        (∏ i, if l = some i.val then m i else 1) = ∏ i, m i := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    split <;> simp
  rw [← Nat.cast_mul,exactSize,← exp_add,show 0.0125*V + 0.474*V = 0.4865*V by ring] at a
  exact a

theorem rowWeightBound (vp : 0 < V) (el : 19 < log (k:ℝ))
    (hm : m ∈ rows k V R l) : 0 ≤ rowWeight V l m ∧ rowWeight V l m ≤ 1 := by
  have kp : k ≠ 0 := by intro e;rw [e,Nat.cast_zero,log_zero] at el;norm_num at el
  have h : 0 < Rate.height k V := by
    have a := sub_pos.mpr el
    unfold Rate.height
    positivity
  have test (i : Fin k) : 0 ≤ y k V (m i) ∧ y k V (m i) ≤ 1 := by
    have l := log_nonneg (show (1:ℝ) ≤ m i by exact_mod_cast (mem_Icc.mp (coordinate vp hm i)).1)
    have a := div_nonneg l h.le
    have b : 1 ≤ 1+log (m i:ℝ)/Rate.height k V := le_add_of_nonneg_right a
    exact ⟨one_div_nonneg.mpr (zero_le_one.trans b),
      (div_le_one (zero_lt_one.trans_le b)).mpr b⟩
  have factors (i : Fin k) : 0 ≤ (if l = some i.val then (1:ℝ) else y k V (m i)) ∧
      (if l = some i.val then (1:ℝ) else y k V (m i)) ≤ 1 := by
    split
    · exact ⟨zero_le_one,le_rfl⟩
    exact test i
  exact ⟨prod_nonneg (fun i _ => (factors i).1),
    prod_le_one (fun i _ => (factors i).1) (fun i _ => (factors i).2)⟩

theorem harmonicCap (vp : 0 < V) :
    ∑ x ∈ Icc 1 ⌊exp V⌋₊, 1/(x:ℝ) ≤ 1+V := by
  have g := harmonic_floor_le_one_add_log (exp V) (one_le_exp_iff.mpr vp.le)
  rw [log_exp,harmonic_eq_sum_Icc] at g
  simpa only [Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div] using g

theorem countRows (vp : 0 < V) (k R : ℕ) (l : Option ℕ) :
    ((rows k V R l).card:ℝ) ≤ exp (0.4865*V) * (1+V)^k := by
  let S := Fintype.piFinset fun _ : Fin k => Icc 1 ⌊exp V⌋₊
  let g := fun m : Fin k → ℕ => ∏ i, 1/(m i:ℝ)
  have cap : (∑ m ∈ S, g m) ≤ (1+V)^k := by
    unfold S g
    rw [← prod_univ_sum (fun _ : Fin k => Icc 1 ⌊exp V⌋₊) (fun _ n => 1/(n:ℝ))]
    rw [prod_const,card_univ,Fintype.card_fin]
    exact pow_le_pow_left₀ (by positivity) (harmonicCap vp) _
  have sub : rows k V R l ⊆ S := fun m hm => Fintype.mem_piFinset.mpr (coordinate vp hm)
  have total := (sum_le_sum_of_subset_of_nonneg sub
    (show ∀ m ∈ S, m ∉ rows k V R l → 0 ≤ g m by intro m _ _; unfold g;positivity)).trans cap
  apply le_trans _ (mul_le_mul_of_nonneg_left total (exp_pos _).le)
  rw [mul_sum,show ((rows k V R l).card:ℝ) = ∑ _m ∈ rows k V R l, (1:ℝ) by simp]
  apply sum_le_sum
  intro m hm
  have pos : (0:ℝ) < ↑(∏ i, m i : ℕ) := Nat.cast_pos.mpr
    (Nat.pos_of_ne_zero (rowSquarefree hm).ne_zero)
  have eq : g m = 1/↑(∏ i, m i : ℕ) := by simp only [g,one_div,prod_inv_distrib,Nat.cast_prod]
  rw [eq,← mul_div_assoc,mul_one,one_le_div pos]
  exact rowProduct vp hm

#print axioms coordinate
#print axioms longProduct
#print axioms rowProduct
#print axioms rowWeightBound
#print axioms harmonicCap
#print axioms countRows
end Gap287.G41.Rounding
