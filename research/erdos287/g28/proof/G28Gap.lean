import G28Rows

/-! Quantifiers on the original set and on an increasing list.
The ordered-list step uses the proof pattern of g27/portable/G27Portable.lean. -/
namespace Gap287.G28
open Finset G27
variable {S : Finset ℕ} {m M K p e : ℕ}

theorem site_attained (h : site M) (big : 2^17000 ≤ M) : ∃ A, fixedUnit M A := by
  obtain ⟨K,p,e,_,_,loss,he,rfl⟩ := h
  exact attainable loss he big

theorem eighth (loss : RowLoss K p) (he : 0 < e)
    (ratio : 8*cutoff K ≤ K) (pos : 0 < m) (start : m ∈ S) (last : K*p^e ∈ S)
    (bounds : ∀ n ∈ S, m ≤ n ∧ n ≤ K*p^e) (one : mass S = 1) :
    1033*(K*p^e) < 100000 * #(holes S m (K*p^e)) := by
  have low := (quantitative loss he pos start last bounds one).1
  have upper := Nat.mul_le_mul_right (p^e) ratio
  rw [Nat.mul_assoc] at upper
  have lower := span_loss pos start bounds one
  omega

theorem site_cost (h : site M)
    (pos : 0 < m) (start : m ∈ S) (last : M ∈ S)
    (bounds : ∀ n ∈ S, m ≤ n ∧ n ≤ M) (one : mass S = 1) :
    489*M < 100000 * #(holes S m M) := by
  obtain ⟨K,p,e,k16,k24,loss,he,rfl⟩ := h
  have ratio : 23*cutoff K ≤ 3*K := by
    unfold cutoff
    interval_cases K <;> decide
  have low := (quantitative loss he pos start last bounds one).1
  have upper := Nat.mul_le_mul_right (p^e) ratio
  rw [Nat.mul_assoc,Nat.mul_assoc] at upper
  have lower := span_loss pos start bounds one
  omega

theorem gap (h : site M) (sub : S ⊆ Icc 2 M) (last : M ∈ S) (one : mass S = 1) :
    ∃ a ∈ S, ∃ b ∈ S, a + 3 ≤ b ∧ ∀ n ∈ S, n ≤ a ∨ b ≤ n := by
  have ne : S.Nonempty := ⟨M, last⟩
  let m := S.min' ne
  have start : m ∈ S := S.min'_mem ne
  have bounds : ∀ n ∈ S, m ≤ n ∧ n ≤ M :=
    fun n hn => ⟨S.min'_le n hn, (mem_Icc.mp (sub hn)).2⟩
  have pos : 0 < m := lt_of_lt_of_le (by decide : 0 < 2) (mem_Icc.mp (sub start)).1
  have miss := site_cost h pos start last bounds one
  obtain ⟨x,hit⟩ := card_pos.mp (show 0 < #(holes S m M) by omega)
  obtain ⟨hx,hxM,nox,nox'⟩ := (hole_iff start).mp hit
  let left := S.filter (fun n => n < x)
  let right := S.filter (fun n => x ≤ n)
  have hl : left.Nonempty := ⟨m, mem_filter.mpr ⟨start,hx⟩⟩
  have hr : right.Nonempty := ⟨M, mem_filter.mpr ⟨last,hxM⟩⟩
  obtain ⟨ha, ax⟩ := mem_filter.mp (left.max'_mem hl)
  obtain ⟨hb, xb⟩ := mem_filter.mp (right.min'_mem hr)
  have al : left.max' hl ≠ x-1 := fun e => nox (e ▸ ha)
  have br : right.min' hr ≠ x := fun e => nox' (e ▸ hb)
  refine ⟨_, ha, _, hb, by omega, ?_⟩
  intro n hn
  rcases lt_or_ge n x with hh | hh
  · exact .inl (left.le_max' n (mem_filter.mpr ⟨hn, hh⟩))
  · exact .inr (right.min'_le n (mem_filter.mpr ⟨hn, hh⟩))

theorem orderedGap {k : ℕ} (hk : 2 ≤ k) (s : Fin k → ℕ)
    (mono : StrictMono s) (first : 1 < s ⟨0, by omega⟩)
    (one : (∑ i, 1 / (s i : ℝ)) = 1)
    (h : site (s ⟨k-1, by omega⟩)) :
    ∃ i j : Fin k, j.val = i.val + 1 ∧ s i + 3 ≤ s j := by
  let F := univ.image s
  have mem (i : Fin k) : s i ∈ F := mem_image.mpr ⟨i, mem_univ _, rfl⟩
  have sub : F ⊆ Icc 2 (s ⟨k-1, by omega⟩) := by
    intro n hn
    obtain ⟨i, _, rfl⟩ := mem_image.mp hn
    refine mem_Icc.mpr ⟨first.trans_le (mono.monotone (Fin.le_def.mpr (Nat.zero_le _))), ?_⟩
    exact mono.monotone (Fin.le_def.mpr (show i.val ≤ k - 1 by omega))
  have mass : (∑ n ∈ F, 1 / (n : ℝ)) = 1 := by
    unfold F
    rw [sum_image mono.injective.injOn]
    exact one
  obtain ⟨a, ha, b, hb, jump, split⟩ := gap h sub (mem _) mass
  obtain ⟨i, _, rfl⟩ := mem_image.mp ha
  obtain ⟨j, _, rfl⟩ := mem_image.mp hb
  have ij : i.val < j.val := Fin.lt_def.mp (mono.lt_iff_lt.mp (by omega))
  refine ⟨i, j, ?_, jump⟩
  by_contra no
  let t : Fin k := ⟨i.val + 1, by omega⟩
  have it : i < t := Fin.lt_def.mpr (Nat.lt_succ_self _)
  have tj : t < j := Fin.lt_def.mpr (show i.val + 1 < j.val by omega)
  exact (split _ (mem t)).elim (mono it).not_ge (mono tj).not_ge

#print axioms site_attained
#print axioms eighth
#print axioms site_cost
#print axioms gap
#print axioms orderedGap
end Gap287.G28
