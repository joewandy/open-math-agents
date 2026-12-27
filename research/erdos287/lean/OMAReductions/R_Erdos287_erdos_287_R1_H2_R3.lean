import OMAReductions.R_Erdos287_erdos_287_R1
import Mathlib.Algebra.BigOperators.Ring.Finset

-- Reduction Erdos287.erdos_287.R1.H2.R3 of step Erdos287.erdos_287.R1.H2
-- Credit: @sloan111
-- Parent by @marcusbuffett. Uses the crossing lemma of our original R3.
-- Peng's prime exclusion and David Rosa's simultaneous requests motivate this
-- reduction to independent prime rows with gap clauses between different rows.
-- External report, witnesses and scope of the hypotheses at
-- https://github.com/sloan111/open-math-agents/tree/erdos287-adjacent-multiples/research/erdos287/nine-hours

namespace OMA.R_Erdos287_erdos_287_R1_H2_R3

open Erdos287

/-- The small search, as in the first step of R3. -/
def H1 : Prop :=
  ∀ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ),
    StrictMono s → 1 < s ⟨0, by omega⟩ →
    ∑ i : Fin k, 1 / (s i : ℝ) = 1 →
    s ⟨k - 1, by omega⟩ ≤ 37 → 3 ≤ max_gap k s


/-- Adjacent forbidden sites. The last pair uses a projection to 38 primes
on each side. The numerical certificate is external to this implication. -/
def H2 : Prop :=
  ∀ B : ℕ, 38 ≤ B → 1000000 * B ≤ 1116544 * 2 ^ 13475 →
    ∃ x : ℕ, x + 1 ≤ B ∧ (∑ n ∈ Finset.Ioc x B, 1 / (n : ℝ)) < 1 ∧
      ∀ y : ℕ, (y = x ∨ y = x + 1) →
        ∃ p D : ℕ, Nat.Prime p ∧ p ∣ y ∧ p ∣ D ∧
          (∀ n ∈ Finset.Icc 2 B, n ∣ D) ∧
          (∀ n ∈ Finset.Icc 2 B, ¬ p ∣ n → p ∣ D / n) ∧
          ∀ W : Finset ℕ, W ⊆ Finset.Icc 2 B → (∀ n ∈ W, p ∣ n) →
            y ∈ W → ¬ p ∣ (∑ n ∈ W, D / n)

/-- Open tail. Pick finitely many prime rows. Even if each independently
chooses a locally legal subset of its multiples, some adjacent pair must
be missed by the two responsible rows. The pair may depend on all choices.
The finite example in Section 6 illustrates the test, not uniform coverage. -/
def H3 : Prop :=
  ∀ A B : ℕ, 2 ≤ A → A ≤ B → 1116544 * 2 ^ 13475 < 1000000 * B →
    1 ≤ (∑ n ∈ Finset.Icc A B, 1 / (n : ℝ)) →
    ∃ (P : Finset ℕ) (D : ℕ), (∀ n ∈ Finset.Icc 2 B, n ∣ D) ∧
      (∀ p ∈ P, Nat.Prime p ∧ p ∣ D ∧ ∀ n ∈ Finset.Icc 2 B, ¬ p ∣ n → p ∣ D / n) ∧
      ∀ W : ℕ → Finset ℕ,
        (∀ p ∈ P, W p ⊆ Finset.Icc A B ∧ (∀ n ∈ W p, p ∣ n) ∧
          p ∣ (∑ n ∈ W p, D / n)) →
        ∃ j p q : ℕ, A ≤ j ∧ j + 1 ≤ B ∧ p ∈ P ∧ q ∈ P ∧
          p ∣ j ∧ q ∣ j+1 ∧ j ∉ W p ∧ j+1 ∉ W q

lemma cross_pair (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ) (x : ℕ)
    (hleft : s ⟨0, by omega⟩ ≤ x) (hright : x + 1 ≤ s ⟨k - 1, by omega⟩)
    (hmiss : ∀ i, ¬ (s i = x ∨ s i = x + 1)) : 3 ≤ max_gap k s := by
  by_contra h
  have steps (i : ℕ) (hi : i + 1 < k) :
      s ⟨i + 1, hi⟩ - s ⟨i, by omega⟩ ≤ max_gap k s := by
    unfold max_gap
    exact Finset.le_sup (f := fun j : Fin (k - 1) =>
      s ⟨j.val + 1, by omega⟩ - s ⟨j.val, by omega⟩)
      (Finset.mem_univ (⟨i, by omega⟩ : Fin (k - 1)))
  have allbelow : ∀ (i : ℕ) (hi : i < k), s ⟨i, hi⟩ < x := by
    intro i
    induction i with
    | zero =>
      intro hi
      have := hmiss ⟨0, hi⟩
      omega
    | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      have hstep := steps i hi
      have hskip := hmiss ⟨i + 1, hi⟩
      omega
  have := allbelow (k - 1) (by omega)
  omega

lemma row_test (B p D : ℕ) (S : Finset ℕ) (hs : S ⊆ Finset.Icc 2 B)
    (hu : (∑ n ∈ S, 1 / (n : ℝ)) = 1) (hd : p ∣ D)
    (hall : ∀ n ∈ Finset.Icc 2 B, n ∣ D) : p ∣ (∑ n ∈ S, D / n) := by
  have he : (∑ n ∈ S, ((D / n : ℕ) : ℝ)) = (D : ℝ) := by
    calc
      _ = ∑ n ∈ S, (D : ℝ) * (1 / (n : ℝ)) := by
        apply Finset.sum_congr rfl
        intro n hn
        have hn0 : 0 < n := lt_of_lt_of_le (by decide : 0 < 2) (Finset.mem_Icc.mp (hs hn)).1
        have hnR : (n : ℝ) ≠ 0 := by positivity
        rw [mul_one_div, eq_div_iff hnR, ← Nat.cast_mul, Nat.div_mul_cancel (hall n (hs hn))]
      _ = _ := by rw [← Finset.mul_sum, hu, mul_one]
  have he' : (∑ n ∈ S, D / n) = D := by exact_mod_cast he
  rw [he']
  exact hd


lemma restrict_row (B p D : ℕ) (S : Finset ℕ) (hs : S ⊆ Finset.Icc 2 B)
    (hu : (∑ n ∈ S, 1 / (n : ℝ)) = 1) (hd : p ∣ D)
    (hall : ∀ n ∈ Finset.Icc 2 B, n ∣ D)
    (off : ∀ n ∈ Finset.Icc 2 B, ¬ p ∣ n → p ∣ D / n) :
    p ∣ (∑ n ∈ S.filter (fun n => p ∣ n), D / n) := by
  have h := row_test B p D S hs hu hd hall
  rw [← Finset.sum_filter_add_sum_filter_not S (fun n => p ∣ n)] at h
  have hout : p ∣ (∑ n ∈ S.filter (fun n => ¬ p ∣ n), D / n) := by
    apply Finset.dvd_sum
    intro n hn
    exact off n (hs (Finset.mem_filter.mp hn).1) (Finset.mem_filter.mp hn).2
  exact (Nat.dvd_add_iff_left hout).mpr h

theorem main : H1 → H2 → H3 → OMA.R_Erdos287_erdos_287_R1.H2 := by
  intro small finite tail k hk s hs h0 hu hgap
  let A := s ⟨0, by omega⟩
  let B := s ⟨k - 1, by omega⟩
  by_cases hb : B ≤ 37
  · have h := small k hk s hs h0 hu hb
    omega
  let S := Finset.univ.image s
  have bounds (n : ℕ) (hn : n ∈ S) : A ≤ n ∧ n ≤ B := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hn
    exact ⟨hs.monotone (Fin.le_def.mpr (Nat.zero_le _)),
      hs.monotone (Fin.le_def.mpr (by change i.val ≤ k - 1; omega))⟩
  have hs' : S ⊆ Finset.Icc 2 B := by
    intro n hn
    exact Finset.mem_Icc.mpr ⟨le_trans h0 (bounds n hn).1, (bounds n hn).2⟩
  have sumS : (∑ n ∈ S, 1 / (n : ℝ)) = 1 := by
    unfold S
    rw [Finset.sum_image hs.injective.injOn]
    exact hu
  have cover (j : ℕ) (hl : A ≤ j) (hr : j + 1 ≤ B) : j ∈ S ∨ j+1 ∈ S := by
    by_contra h
    have hmiss : ∀ i, ¬ (s i = j ∨ s i = j + 1) := by
      intro i hi
      have mem : s i ∈ S := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      rcases hi with e | e
      · rw [e] at mem
        exact h (Or.inl mem)
      · rw [e] at mem
        exact h (Or.inr mem)
    have hg := cross_pair k hk s j hl hr hmiss
    omega

  have hAB : A ≤ B := (bounds A (Finset.mem_image.mpr
    ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩)).2
  have hin : S ⊆ Finset.Icc A B := fun n hn => Finset.mem_Icc.mpr (bounds n hn)
  by_cases cut : 1000000 * B ≤ 1116544 * 2 ^ 13475
  · obtain ⟨x,hx,ht,bad⟩ := finite B (by omega) cut
    have hl : A ≤ x := by
      by_contra ha
      have sub : S ⊆ Finset.Ioc x B := fun n hn => Finset.mem_Ioc.mpr
        ⟨lt_of_lt_of_le (Nat.lt_of_not_ge ha) (bounds n hn).1, (bounds n hn).2⟩
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => 1 / (n : ℝ))
        sub (by intros; exact div_nonneg zero_le_one (Nat.cast_nonneg _))
      rw [sumS] at hle
      exact (not_lt_of_ge hle) ht
    have no (y : ℕ) (hy : y = x ∨ y = x+1) : y ∉ S := by
      obtain ⟨p,D,_,py,hd,hall,off,fail⟩ := bad y hy
      intro hym
      exact fail (S.filter (fun n => p ∣ n))
        (fun _ hn => hs' (Finset.mem_filter.mp hn).1)
        (fun _ hn => (Finset.mem_filter.mp hn).2) (Finset.mem_filter.mpr ⟨hym,py⟩)
        (restrict_row B p D S hs' sumS hd hall off)
    exact (cover x hl hx).elim (no x (Or.inl rfl)) (no (x+1) (Or.inr rfl))
  · have mass := Finset.sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => 1 / (n : ℝ))
      hin (by intros; exact div_nonneg zero_le_one (Nat.cast_nonneg _))
    rw [sumS] at mass
    obtain ⟨P,D,hall,rows,fail⟩ := tail A B h0 hAB (Nat.lt_of_not_ge cut) mass
    let W := fun p : ℕ => S.filter (fun n => p ∣ n)
    have legal : ∀ p ∈ P, W p ⊆ Finset.Icc A B ∧ (∀ n ∈ W p, p ∣ n) ∧
        p ∣ (∑ n ∈ W p, D / n) := by
      intro p hp
      obtain ⟨_,hd,off⟩ := rows p hp
      exact ⟨fun _ hn => hin (Finset.mem_filter.mp hn).1,
        fun _ hn => (Finset.mem_filter.mp hn).2, restrict_row B p D S hs' sumS hd hall off⟩
    obtain ⟨j,p,q,hl,hr,_,_,pj,qj,np,nq⟩ := fail W legal
    rcases cover j hl hr with h | h
    · exact np (Finset.mem_filter.mpr ⟨h,pj⟩)
    · exact nq (Finset.mem_filter.mpr ⟨h,qj⟩)

end OMA.R_Erdos287_erdos_287_R1_H2_R3
