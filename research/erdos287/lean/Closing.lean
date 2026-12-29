import Example
import Jump
import OMAReductions.R_Erdos287_erdos_287_R1_H2_R3

/-! Original-list consequence of a fixed obstruction and the concrete chain. -/

namespace Gap287.G24.Contact
open G23 Finset
variable {M : ℕ}

/- Apply the original-list implication of G23 Continuous.safe here. -/
open OMA.R_Erdos287_erdos_287_R1_H2_R3

theorem safe {M : ℕ} (h : ∀ A : ℕ, 2 ≤ A → A ≤ M →
    1 ≤ (∑ n ∈ Icc A M, 1 / (n : ℝ)) → LocalRange.Independent A M) :
    Jump.SafeAt M := by
  intro k hk s mono first mass last
  let A := s ⟨0, by omega⟩
  let S := univ.image s
  have hin : S ⊆ Icc A M := by
    intro n hn
    obtain ⟨i, _, rfl⟩ := mem_image.mp hn
    exact mem_Icc.mpr ⟨mono.monotone (Fin.le_def.mpr (Nat.zero_le _)),
      (mono.monotone (Fin.le_def.mpr (by change i.val ≤ k - 1; omega))).trans last.le⟩
  have sub : S ⊆ Icc 2 M := fun n hn =>
    mem_Icc.mpr ⟨le_trans first (mem_Icc.mp (hin hn)).1, (mem_Icc.mp (hin hn)).2⟩
  have total : (∑ n ∈ S, 1 / (n : ℝ)) = 1 := by
    unfold S
    rw [sum_image mono.injective.injOn]
    exact mass
  have le : A ≤ M := (mem_Icc.mp (hin (mem_image.mpr
    ⟨⟨0, by omega⟩, mem_univ _, rfl⟩))).2
  have enough := sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => 1 / (n : ℝ))
    hin (fun n _ _ => div_nonneg zero_le_one (Nat.cast_nonneg n))
  rw [total] at enough
  obtain ⟨P, D, all, rows, fail⟩ := h A first le enough
  let W := fun p : ℕ => S.filter (p ∣ ·)
  have legal : ∀ p ∈ P, W p ⊆ Icc A M ∧ (∀ n ∈ W p, p ∣ n) ∧
      p ∣ (∑ n ∈ W p, D / n) := by
    intro p hp
    obtain ⟨_, hd, off⟩ := rows p hp
    exact ⟨fun _ hn => hin (mem_filter.mp hn).1, fun _ hn => (mem_filter.mp hn).2,
      restrict_row M p D S sub total hd all off⟩
  obtain ⟨j, p, q, left, right, _, _, dp, dq, skip, skip'⟩ := fail W legal
  refine cross_pair k hk s j left (right.trans last.ge) ?_
  intro i hit
  have mem : s i ∈ S := mem_image.mpr ⟨i, mem_univ _, rfl⟩
  rcases hit with e | e
  · rw [e] at mem
    exact skip (mem_filter.mpr ⟨mem, dp⟩)
  · rw [e] at mem
    exact skip' (mem_filter.mpr ⟨mem, dq⟩)

theorem gap (f : LocalRange.Fixed M) : Jump.SafeAt M :=
  safe (fun _ first _ total => f.independent first total)

theorem original : Jump.Range lower upper :=
  fun M lo hi => gap (interval M lo hi)

#print axioms safe
#print axioms gap
#print axioms original
end Gap287.G24.Contact
