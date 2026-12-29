import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Necessary bounds on the first denominator of a hypothetical counterexample. -/
open Real Finset
namespace Gap287

/-- The first chosen term is no larger than half the last one. -/
theorem first_le_half {A : Finset ℕ} {m M : ℕ} (hpos : 0 < m) (hlt : m < M)
    (hrange : ∀ n ∈ A, m ≤ n ∧ n ≤ M) (hM : M ∈ A)
    (h1 : ∑ n ∈ A, 1/(n:ℝ) = 1) : m ≤ M / 2 := by
  have hpos' : 0 < (m:ℝ) := by exact_mod_cast hpos
  have hstrict : ∑ n ∈ A, 1/(n:ℝ) < ∑ _n ∈ A, 1/(m:ℝ) := by
    refine sum_lt_sum (fun n hn => one_div_le_one_div_of_le hpos' ?_) ⟨M,hM,?_⟩
    · exact_mod_cast (hrange n hn).1
    · exact one_div_lt_one_div_of_lt hpos' (by exact_mod_cast hlt)
  rw [h1, sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one, one_lt_div hpos'] at hstrict
  have hcard : m < A.card := by exact_mod_cast hstrict
  have ht : A.card ≤ M+1-m := Nat.card_Icc m M ▸
    card_le_card (show A ⊆ Icc m M from fun n hn => mem_Icc.mpr (hrange n hn))
  omega

private lemma log_increment {n : ℕ} (hn : 0 < n) :
    log (↑(n+1:ℕ)) - log n ≤ 1/(n:ℝ) := by
  have h : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [← log_div (by positivity) h.ne']
  refine (log_le_sub_one_of_pos (by positivity)).trans ?_
  push_cast
  field_simp
  linarith

private lemma log_lower {m M : ℕ} (hpos : 0 < m) (hM : m ≤ M) :
    log (↑(M+1:ℕ)) - log m ≤ ∑ n ∈ Icc m M, 1/(n:ℝ) := by
  induction M, hM using Nat.le_induction with
  | base => simpa only [Icc_self, sum_singleton] using log_increment hpos
  | succ M hm ih =>
    rw [sum_Icc_succ_top (by omega)]
    linarith [log_increment (show 0 < M+1 by omega)]

/-- Cover the full interval by the original terms and their successors.
Their combined mass is at most two. -/
theorem first_above {A : Finset ℕ} {m M : ℕ} (hpos : 0 < m) (hM : m ≤ M)
    (hrange : ∀ n ∈ A, m ≤ n ∧ n ≤ M) (hm : m ∈ A)
    (hpairs : ∀ n, m ≤ n → n < M → n ∈ A ∨ n+1 ∈ A)
    (h1 : ∑ n ∈ A, 1/(n:ℝ) = 1) : 13533*M < 100000*m := by
  let B := A.image (fun n => n+1)
  let f (n : ℕ) : ℝ := 1/(n:ℝ)
  have hsub : Icc m M ⊆ A ∪ B := by
    intro n hn
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hn
    apply mem_union.mpr
    by_cases he : m = n
    · exact Or.inl (he ▸ hm)
    rcases hpairs (n-1) (by omega) (by omega) with hl|hr
    · exact Or.inr (mem_image.mpr ⟨n-1,hl,by omega⟩)
    · exact Or.inl (by rwa [Nat.sub_add_cancel (by omega)] at hr)
  have hb : ∑ n ∈ B, f n ≤ ∑ n ∈ A, f n := by
    unfold B
    rw [sum_image (fun i _ j _ h => Nat.add_right_cancel h)]
    refine sum_le_sum fun i hi => one_div_le_one_div_of_le ?_ ?_
    · exact_mod_cast hpos.trans_le (hrange _ hi).1
    · exact_mod_cast Nat.le_succ i
  have hnn : 0 ≤ ∑ n ∈ A ∩ B, f n := sum_nonneg (by intros; dsimp [f]; positivity)
  have hh : log ↑(M+1:ℕ) - log m ≤ 2 := by
    apply (log_lower hpos hM).trans
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)).trans ?_
    change ∑ n ∈ A ∪ B, f n ≤ 2
    change ∑ n ∈ A, f n = 1 at h1
    linarith only [h1,hb,hnn,sum_union_inter (s₁ := A) (s₂ := B) (f := f)]
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hpos
  rw [← log_div (by positivity) hm'.ne', log_le_iff_le_exp (by positivity),
      div_le_iff₀ hm'] at hh
  have he : exp 2 ≤ 7.3891 := by
    rw [show (2:ℝ) = 1+1 by norm_num, exp_add]
    nlinarith [exp_one_lt_d9, exp_pos 1]
  have ht : 13533*(M:ℝ) < 100000*(m:ℝ) := by
    push_cast at hh
    linarith [mul_le_mul_of_nonneg_right he hm'.le]
  exact_mod_cast ht

#print axioms first_le_half
#print axioms first_above
end Gap287
