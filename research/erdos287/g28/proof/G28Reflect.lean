import RowCheck
import Mathlib.Data.Nat.ModEq

/-! The converse to the G27 bitset certificate. A surviving bit has a real
subset witness. The two shifts carry disjoint cases of addition modulo p. -/

namespace Gap287.G28
open Finset G27

variable {p D a K lo i : ℕ}

private theorem prevBit {B w : ℕ} (hp : 0 < p)
    (h : (rowStep p (w%p) B).testBit i = true) :
    B.testBit i = true ∨ ∃ r, B.testBit r = true ∧ ∀ n : ℕ, n % p = r → (n+w)%p = i := by
  simp only [rowStep, Nat.testBit_or, Nat.testBit_and,
    Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.one_shiftLeft,
    Nat.testBit_two_pow_sub_one, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at h
  have hw := Nat.mod_lt w hp
  rcases h with (h|⟨⟨a,b⟩,c⟩)|h
  · exact Or.inl h
  · right
    refine ⟨_,b,fun n hn => ?_⟩
    rw [Nat.add_mod, hn, Nat.sub_add_cancel a, Nat.mod_eq_of_lt c]
  · right
    refine ⟨_,h,fun n hn => ?_⟩
    have small := Nat.mod_lt n hp
    have he : p - w%p + i + w%p = i + p := by omega
    rw [Nat.add_mod,hn,he,Nat.add_mod_right,Nat.mod_eq_of_lt (show i < p by omega)]

private theorem realizeBit (hp : 0 < p)
    (h : (rowMask p D lo a K).testBit i = true) :
    ∃ A : Finset ℕ, A ⊆ Icc lo K ∧ a ∉ A ∧ (D/a + ∑ j ∈ A, D/j)%p = i := by
  induction K generalizing i with
  | zero =>
    simp only [rowMask, Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at h
    exact ⟨∅, empty_subset _, notMem_empty _, by simpa using h⟩
  | succ K ih =>
    have keep {i : ℕ} (h0 : (rowMask p D lo a K).testBit i = true) :
        ∃ A : Finset ℕ, A ⊆ Icc lo (K+1) ∧ a ∉ A ∧ (D/a + ∑ j ∈ A, D/j)%p = i := by
      obtain ⟨A,sub,ha,hA⟩ := ih h0
      exact ⟨A, sub.trans (Icc_subset_Icc le_rfl (Nat.le_succ _)),ha,hA⟩
    rw [rowMask] at h
    split at h
    · rename_i ha
      rcases prevBit hp h with h0|⟨r,hr,add⟩
      · exact keep h0
      obtain ⟨A,sub,hn,hA⟩ := ih hr
      have out : K+1 ∉ A := fun h => (Nat.lt_irrefl _) (mem_Icc.mp (sub h)).2
      refine ⟨insert (K+1) A,insert_subset (mem_Icc.mpr ⟨ha.1,le_rfl⟩)
        (sub.trans (Icc_subset_Icc le_rfl (Nat.le_succ _))), ?_,?_⟩
      · exact fun t => (mem_insert.mp t).elim (Ne.symm ha.2) hn
      · rw [sum_insert out, Nat.add_comm (D/(K+1)), ← Nat.add_assoc]
        exact add _ hA
    · exact keep h

theorem anchored_iff (hp : 0 < p) (l : lo ≤ a) (u : a ≤ K) :
    rowExcluded p D lo K a = false ↔
      ∃ J : Finset ℕ, J ⊆ Icc lo K ∧ a ∈ J ∧ p ∣ ∑ j ∈ J, D/j := by
  constructor
  · intro h
    have bit : (rowMask p D lo a K).testBit 0 = true := by simpa [rowExcluded] using h
    obtain ⟨A,sub,ha,hA⟩ := realizeBit hp bit
    exact ⟨insert a A, insert_subset (mem_Icc.mpr ⟨l,u⟩) sub, mem_insert_self _ _,
      by rw [sum_insert ha]; exact Nat.dvd_of_mod_eq_zero hA⟩
  · rintro ⟨J,sub,inc,dv⟩
    exact rowExcluded_sound hp sub inc dv

#print axioms anchored_iff
end Gap287.G28
