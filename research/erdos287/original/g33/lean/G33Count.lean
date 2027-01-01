import Exclusion
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
An omission up to a given ceiling controls a whole interval of maxima.
The counting argument takes disjoint intervals, so it requires no
independence or multiplicity assumption about the omissions.
-/

namespace Gap287.G33
open Finset Real

/-- Every strictly increasing unit sum with maximum M has a successive gap of at least three. -/
def Safe (M : ℕ) : Prop :=
  ∀ ⦃k : ℕ⦄ (hk : 2 ≤ k) (s : Fin k → ℕ), StrictMono s → 1 < s ⟨0,by omega⟩ →
    (∑ i, 1 / (s i : ℝ)) = 1 → s ⟨k-1,by omega⟩ = M →
    ∃ i j : Fin k, j.val = i.val + 1 ∧ s i + 3 ≤ s j

/-- Both sites are absent from every unit sum supported on [2,N]. -/
def Omitted (N z : ℕ) : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 2 N → (∑ i ∈ A, 1 / (i : ℝ)) = 1 → z ∉ A ∧ z+1 ∉ A

/-- Telescope log increments, as in the earlier MassWindow comparison. -/
private lemma harmonic {z m : ℕ} (hz : 0 < z) (hm : z ≤ m) :
    ∑ n ∈ Ioc z m, 1 / (n : ℝ) ≤ log m - log z := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [sum_Ioc_succ_top hm]
    have ha : (0 : ℝ) < m := by exact_mod_cast hz.trans_le hm
    have hb : (0 : ℝ) < ↑(m+1 : ℕ) := by positivity
    have h := log_le_sub_one_of_pos (div_pos ha hb)
    rw [log_div ha.ne' hb.ne'] at h
    have eq : 1 / (↑(m+1 : ℕ) : ℝ) + ((m : ℝ) / ↑(m+1 : ℕ) - 1) = 0 := by
      push_cast
      field_simp
      ring
    linarith

/-- A list with no large step would have to lie wholly above the omitted pair.
The entire harmonic sum above the pair falls short of one. -/
theorem saved {N z M : ℕ} («omit» : Omitted N z) (lo : z ≤ M) (top : M ≤ N)
    (hi : 1000*M ≤ 2718*z) : Safe M := by
  intro k hk s mono first total last
  cases k with
  | zero => omega
  | succ r =>
    change s (Fin.last r) = M at last
    change 1 < s 0 at first
    let A := univ.image s
    have one : (∑ n ∈ A, 1 / (n : ℝ)) = 1 := by
      unfold A
      rw [sum_image mono.injective.injOn, total]
    have mem (i) : s i ∈ A := mem_image_of_mem _ (mem_univ i)
    have bounds : ∀ n ∈ A, 2 ≤ n ∧ n ≤ M := by
      intro n hn
      obtain ⟨i,_,rfl⟩ := mem_image.mp hn
      exact ⟨first.trans_le (mono.monotone (Fin.zero_le i)),
        (mono.monotone (Fin.le_last i)).trans last.le⟩
    obtain ⟨absent₁,absent₂⟩ := «omit» A (fun n hn =>
      mem_Icc.mpr ⟨(bounds n hn).1,(bounds n hn).2.trans top⟩) one
    have holes (i) : s i ≠ z ∧ s i ≠ z+1 :=
      ⟨fun h => absent₁ (h ▸ mem i),fun h => absent₂ (h ▸ mem i)⟩
    by_contra no
    have above (i : Fin (r+1)) : z+2 ≤ s i := by
      induction i using Fin.reverseInduction with
      | last =>
        have := holes (Fin.last r)
        omega
      | cast i ih =>
        have step : ¬ s i.castSucc + 3 ≤ s i.succ := fun h =>
          no ⟨i.castSucc,i.succ,rfl,h⟩
        have := holes i.castSucc
        omega
    have sub : A ⊆ Ioc (z+1) M := by
      intro n hn
      refine mem_Ioc.mpr ⟨?_,(bounds n hn).2⟩
      obtain ⟨i,_,rfl⟩ := mem_image.mp hn
      exact above i
    have low : z+1 ≤ M := by have := above (Fin.last r); omega
    have zl : (0 : ℝ) < ↑(z+1 : ℕ) := by positivity
    have ml : (0 : ℝ) < M := zl.trans_le (by exact_mod_cast low)
    have cap : 1000*(M : ℝ) ≤ 2718*↑(z+1 : ℕ) := by
      exact_mod_cast (show 1000*M ≤ 2718*(z+1) by omega)
    have small : (∑ n ∈ A, 1 / (n : ℝ)) < 1 := by
      apply (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => by positivity)).trans_lt
      apply (harmonic (Nat.succ_pos z) low).trans_lt
      rw [← log_div ml.ne' zl.ne', log_lt_iff_lt_exp (by positivity), div_lt_iff₀ zl]
      linarith [mul_lt_mul_of_pos_right exp_one_gt_d9 zl]
    exact small.ne one

/-- Count safe maxima in the half-open interval [X,T). -/
noncomputable def safeCount (X T : ℕ) : ℕ := by
  classical
  exact ((Ico X T).filter Safe).card

/-- Count every integer below X toward the induction, even if its status is unknown. -/
private noncomputable def credited (X T : ℕ) : Finset ℕ := by
  classical
  exact (range T).filter fun n => n < X ∨ Safe n

private lemma mem_credited {X T n : ℕ} :
    n ∈ credited X T ↔ n < T ∧ (n < X ∨ Safe n) := by
  classical
  simp only [credited,mem_filter,mem_range]

/-- At a ceiling T, the new interval is [z,min(T,⌈2.718z⌉)).
The induction already accounts for the integers below z. -/
private lemma credited_bound {X : ℕ}
    (h : ∀ N : ℕ, X ≤ N → ∃ z : ℕ, 1633*N < 10000*z ∧ z+1 ≤ N ∧ Omitted N z)
    (T : ℕ) : 335*T ≤ 1000 * (credited X T).card := by
  induction T using Nat.strong_induction_on with
  | h T ih =>
    by_cases start : X ≤ T
    · obtain ⟨z,ratio,bound,miss⟩ := h T start
      have prev := ih z bound
      let U := min T ((2718*z + 999) / 1000)
      have zu : z ≤ U := by unfold U; omega
      have ut : U ≤ T := min_le_left ..
      have split : Disjoint (credited X z) (Ico z U) := by
        refine disjoint_left.mpr fun n hn hi => ?_
        exact (mem_credited.mp hn).1.not_ge (mem_Ico.mp hi).1
      have sub : credited X z ∪ Ico z U ⊆ credited X T := by
        intro n hn
        apply mem_credited.mpr
        rcases mem_union.mp hn with old | new
        · obtain ⟨nz,ok⟩ := mem_credited.mp old
          exact ⟨nz.trans_le (by omega),ok⟩
        · obtain ⟨zn,nu⟩ := mem_Ico.mp new
          have nt := nu.trans_le ut
          exact ⟨nt,.inr (saved miss zn nt.le (by unfold U at nu; omega))⟩
      have add := card_le_card sub
      rw [card_union_of_disjoint split,Nat.card_Ico] at add
      have room : U = T ∨ 2718*z ≤ 1000*U := by unfold U; omega
      rcases room with endpt | long
      · omega
      · omega
    · have sub : range T ⊆ credited X T := by
        intro n hn
        have nt := mem_range.mp hn
        exact mem_credited.mpr ⟨nt,.inl (by omega)⟩
      have size := card_le_card sub
      rw [card_range] at size
      omega

/-- If every ceiling from X supplies the indicated omitted pair, at least
0.335 T − X distinct safe maxima lie in [X,T). All arithmetic is integral. -/
theorem count {X : ℕ}
    (h : ∀ N : ℕ, X ≤ N → ∃ z : ℕ, 1633*N < 10000*z ∧ z+1 ≤ N ∧ Omitted N z)
    (T : ℕ) : 335*T ≤ 1000 * safeCount X T + 1000*X := by
  classical
  have sub : credited X T ⊆ ((Ico X T).filter Safe) ∪ range X := by
    intro n hn
    obtain ⟨nt,early | ok⟩ := mem_credited.mp hn
    · exact mem_union_right _ (mem_range.mpr early)
    · by_cases low : n < X
      · exact mem_union_right _ (mem_range.mpr low)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨le_of_not_gt low,nt⟩,ok⟩)
  have size := (card_le_card sub).trans (card_union_le _ _)
  rw [card_range] at size
  have total := credited_bound h T
  unfold safeCount
  omega

#print axioms saved
#print axioms count

end Gap287.G33
