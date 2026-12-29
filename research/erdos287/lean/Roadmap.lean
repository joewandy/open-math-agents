import Criterion
import SevenInterval

/-!
A finite decision criterion for the middle interval. There are no assertions
of a count, a tail estimate, or a theorem outside the specified hypotheses.
-/

open Finset
namespace Gap287

def Safe (M : ℕ) : Prop :=
  ∀ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ),
    StrictMono s → 1 < s ⟨0,by omega⟩ → ∑ i, 1/(s i:ℝ) = 1 →
    s ⟨k-1,by omega⟩ = M → 3 ≤ Erdos287.max_gap k s

/-- The two alternative pure counting tests each imply the original result
at the given maximum. -/
theorem gap_of_enough {M : ℕ} (h : Enough M) : Safe M := by
  intro k hk s hmono hfirst hs he
  cases k with
  | zero => omega
  | succ r =>
    change s (Fin.last r) = M at he
    change 1 < s 0 at hfirst
    subst M
    let A := univ.image s
    have hmem (i) : s i ∈ A := mem_image_of_mem _ (mem_univ i)
    have hsum : mass A = 1 := by
      unfold mass A
      rw [sum_image hmono.injective.injOn,hs]
    have hrange : ∀ n ∈ A, s 0 ≤ n ∧ n ≤ s (Fin.last r) := by
      intro n hn
      obtain ⟨i,_,rfl⟩ := mem_image.mp hn
      exact ⟨hmono.monotone (Fin.zero_le i),hmono.monotone (Fin.le_last i)⟩
    by_contra! hg
    have hpairs : ∀ n, s 0 ≤ n → n < s (Fin.last r) → n ∈ A ∨ n+1 ∈ A := by
      intro n hl hu
      by_contra! ho
      have hholes (i) : s i ≠ n ∧ s i ≠ n+1 :=
        ⟨fun h => ho.1 (h ▸ hmem i),fun h => ho.2 (h ▸ hmem i)⟩
      have hhi : n+2 ≤ s (Fin.last r) := by
        have := hholes (Fin.last r)
        omega
      have := above_holes s hg hhi hholes 0
      omega
    have hlt : s 0 < s (Fin.last r) :=
      hmono (Fin.lt_def.mpr (by simp; omega))
    exact fails_tests (Nat.zero_lt_one.trans hfirst) hlt hrange (hmem 0)
      (hmem (Fin.last r)) hpairs hsum h

/-- A lower prefix, an upper tail and the two-alternative counting criterion
on the open interval between them suffice. -/
theorem all_gaps {U V : ℕ} (lo : ∀ M, M ≤ U → Safe M)
    (hi : ∀ M, V ≤ M → Safe M)
    (middle : ∀ M, U < M → M < V → Enough M) :
    ∀ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ),
    StrictMono s → 1 < s ⟨0,by omega⟩ →
      ∑ i, 1/(s i:ℝ) = 1 → 3 ≤ Erdos287.max_gap k s := by
  intro k hk s hmono hfirst hs
  let M := s ⟨k-1,by omega⟩
  have hM : Safe M := by
    by_cases hl : M ≤ U
    · exact lo M hl
    by_cases hh : V ≤ M
    · exact hi M hh
    exact gap_of_enough (middle M (Nat.lt_of_not_le hl) (Nat.lt_of_not_le hh))
  exact hM k hk s hmono hfirst hs rfl

#print axioms gap_of_enough
#print axioms all_gaps
end Gap287
