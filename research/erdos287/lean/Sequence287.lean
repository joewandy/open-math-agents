/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import Mathlib

/-! The gap definition and conjecture type are from
FormalConjectures/ErdosProblems/287.lean, revision
9097e2f90e66d2f6244209cb1c07f7120d17ec53. Here the type is a local
proposition. The finite-set construction and implications below are new. -/

namespace Gap287.G23.Sequence287
open Finset

/-- The maximum gap between consecutive terms of a finite sequence `s : Fin k → ℕ`,
i.e., $\max_{0 \le i < k-1} (s(i+1) - s(i))$. -/
def max_gap (k : ℕ) (s : Fin k → ℕ ) : ℕ  :=
   Finset.sup Finset.univ (fun i : Fin (k - 1) =>
      s  ⟨i.val + 1, by omega⟩ - s ⟨i.val, by omega⟩)

def Conjecture : Prop :=
    ∀ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ),
    StrictMono s → 1 < s ⟨0, by omega⟩ →
    ∑ i : Fin k, 1/ (s i : ℝ) = 1 →
    3 ≤ max_gap k s

def Witness (N : ℕ) : Prop :=
  ∃ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ), StrictMono s ∧ 1 < s ⟨0, by omega⟩ ∧
    (∑ i : Fin k, 1 / (s i : ℝ)) = 1 ∧ max_gap k s < 3 ∧
    N ≤ s ⟨k-1, by omega⟩ + 1 ∧ s ⟨k-1, by omega⟩ ≤ N

/-- Sort a rational reciprocal certificate into a sequence satisfying
the original real-valued equation. The largest term is N or N-1. -/
theorem realize {m N : ℕ} {S : Finset ℕ} (low : 2 ≤ m) (width : m+3 ≤ N)
    (sub : S ⊆ Icc m N) (mass : (∑ n ∈ S, (n:ℚ)⁻¹) = 1)
    (meets : ∀ n, m ≤ n → n+1 ≤ N → n ∈ S ∨ n+1 ∈ S) : Witness N := by
  obtain ⟨x,hx,left⟩ : ∃ x ∈ S, x ≤ m+1 := by
    rcases meets m le_rfl (by omega) with h|h
    · exact ⟨m,h,by omega⟩
    · exact ⟨m+1,h,le_rfl⟩
  obtain ⟨y,hy,right⟩ : ∃ y ∈ S, N ≤ y+1 := by
    rcases meets (N-1) (by omega) (by omega) with h|h
    · exact ⟨N-1,h,by omega⟩
    · exact ⟨N-1+1,h,by omega⟩
  have hk : 2 ≤ #S := one_lt_card.mpr ⟨x,hx,y,hy,by omega⟩
  let f : Fin #S ↪o ℕ := S.orderEmbOfFin rfl
  have image : univ.image f = S := S.image_orderEmbOfFin_univ rfl
  have all (z : ℕ) (hz : z ∈ S) : ∃ i, f i = z := by
    rw [← image] at hz
    obtain ⟨i,_,eq⟩ := mem_image.mp hz
    exact ⟨i,eq⟩
  have band (i : Fin #S) : m ≤ f i ∧ f i ≤ N :=
    mem_Icc.mp (sub (S.orderEmbOfFin_mem rfl i))
  let last : Fin #S := ⟨#S-1,by omega⟩
  refine ⟨#S,hk,f,f.strictMono,lt_of_lt_of_le low (band _).1,?_,?_,?_,(band last).2⟩
  · have h := congrArg (fun q : ℚ => (q:ℝ)) mass
    push_cast at h
    rw [← image,sum_image f.injective.injOn] at h
    simpa only [one_div] using h
  · unfold max_gap
    apply Nat.lt_succ_of_le
    apply Finset.sup_le
    intro i _
    let a : Fin #S := ⟨i.val,by omega⟩
    let b : Fin #S := ⟨i.val+1,by omega⟩
    change f b - f a ≤ 2
    have empty (z : ℕ) (hz : z ∈ S) (lo : f a < z) (hi : z < f b) : False := by
      obtain ⟨j,rfl⟩ := all z hz
      have l : i.val < j.val := f.lt_iff_lt.mp lo
      have u : j.val < i.val+1 := f.lt_iff_lt.mp hi
      omega
    by_contra! gap
    have first := (band a).1
    have final := (band b).2
    rcases meets (f a+1) (by omega) (by omega) with h|h
    · exact empty _ h (by omega) (by omega)
    · exact empty _ h (by omega) (by omega)
  · obtain ⟨j,eq⟩ := all y hy
    have le := f.monotone (show j ≤ last from show j.val ≤ #S-1 by omega)
    rw [eq] at le
    exact right.trans (Nat.add_le_add_right le 1)

theorem refute {N : ℕ} (h : Witness N) : ¬ Conjecture := by
  obtain ⟨k,hk,s,increasing,first,mass,gaps,_,_⟩ := h
  exact fun conjecture => gaps.not_ge (conjecture k hk s increasing first mass)

#print axioms realize
#print axioms refute
end Gap287.G23.Sequence287
