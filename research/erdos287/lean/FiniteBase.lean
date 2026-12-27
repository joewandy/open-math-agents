import FormalConjectures.ErdosProblems.«287»
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
/-! For maxima up to 382613443, adjacent exclusions force a gap. -/
-- Adapted for @joewandy from Zed-Rez/erdos-287-lean, Apache-2.0.
-- https://github.com/Zed-Rez/erdos-287-lean/tree/2b2ecb1022cc3bfe249d9733003d3488f2d3027f/P287
-- Combined and trimmed P287, reused StepAB, updated Lean and converted the sum to reals.
namespace LtsPrefix
namespace PCI
open Finset
def max_gap (k : ℕ) (s : Fin k → ℕ ) : ℕ  :=
   Finset.sup Finset.univ (fun i : Fin (k - 1) =>
      s  ⟨i.val + 1, by omega⟩ - s ⟨i.val, by omega⟩)
theorem gap_three_of_two_missing {k : ℕ} (hk : 2 ≤ k) (s : Fin k → ℕ)
    {m : ℕ}
    (hlo : s ⟨0, by omega⟩ ≤ m) (hhi : m + 1 ≤ s ⟨k - 1, by omega⟩)
    (hm : ∀ i, s i ≠ m) (hm1 : ∀ i, s i ≠ m + 1) :
    3 ≤ max_gap k s := by
  classical
  set I := Finset.univ.filter (fun i : Fin k => s i < m) with hIdef
  have h0mem : (⟨0, by omega⟩ : Fin k) ∈ I := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases lt_or_eq_of_le hlo with h | h
    · exact h
    · exact absurd h (hm _)
  have hIne : I.Nonempty := ⟨_, h0mem⟩
  have hjmem : I.max' hIne ∈ I := I.max'_mem hIne
  have hjlt : s (I.max' hIne) < m := (Finset.mem_filter.mp hjmem).2
  have hjlast : ((I.max' hIne : Fin k) : ℕ) + 1 < k := by
    by_contra hcon
    push Not at hcon
    have hval : ((I.max' hIne : Fin k) : ℕ) = k - 1 := by
      have := (I.max' hIne).isLt; omega
    have heq : (I.max' hIne : Fin k) = (⟨k - 1, by omega⟩ : Fin k) := Fin.ext hval
    rw [heq] at hjlt
    omega
  have hj'notmem : (⟨((I.max' hIne : Fin k) : ℕ) + 1, hjlast⟩ : Fin k) ∉ I := by
    intro hmem
    have hle := Finset.le_max' I _ hmem
    rw [Fin.le_def] at hle
    simp only at hle
    omega
  have hj'ge : m ≤ s ⟨((I.max' hIne : Fin k) : ℕ) + 1, hjlast⟩ := by
    by_contra hcon
    push Not at hcon
    exact hj'notmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcon⟩)
  have hj'ge2 : m + 2 ≤ s ⟨((I.max' hIne : Fin k) : ℕ) + 1, hjlast⟩ := by
    have h1 := hm ⟨((I.max' hIne : Fin k) : ℕ) + 1, hjlast⟩
    have h2 := hm1 ⟨((I.max' hIne : Fin k) : ℕ) + 1, hjlast⟩
    omega
  have hidx : ((I.max' hIne : Fin k) : ℕ) < k - 1 := by omega
  have hterm : s ⟨((I.max' hIne : Fin k) : ℕ) + 1, hjlast⟩ - s (I.max' hIne)
      ≤ max_gap k s := by
    have := Finset.le_sup (f := fun i : Fin (k - 1) =>
      s ⟨i.val + 1, by omega⟩ - s ⟨i.val, by omega⟩)
      (Finset.mem_univ (⟨((I.max' hIne : Fin k) : ℕ), hidx⟩ : Fin (k - 1)))
    exact this
  omega
theorem two_mul_first_le_last {k : ℕ} (hk : 2 ≤ k) (s : Fin k → ℕ)
    (hmono : StrictMono s) (hpos : 0 < s ⟨0, by omega⟩)
    (hsum : ∑ i : Fin k, ((s i : ℚ))⁻¹ = 1) :
    2 * s ⟨0, by omega⟩ ≤ s ⟨k - 1, by omega⟩ := by
  classical
  have h0 : (0:ℚ) < (s ⟨0, by omega⟩ : ℚ) := by exact_mod_cast hpos
  have hgrow : ∀ (i : ℕ) (h : i < k), s ⟨0, by omega⟩ + i ≤ s ⟨i, h⟩ := by
    intro i
    induction i with
    | zero => intro h; simp
    | succ n ih =>
        intro h
        have hn : n < k := by omega
        have hstep : s ⟨n, hn⟩ < s ⟨n + 1, h⟩ := by
          apply hmono; simp [Fin.lt_def]
        have := ih hn
        omega
  have hle : ∀ i ∈ Finset.univ, ((s i : ℚ))⁻¹ ≤ ((s ⟨0, by omega⟩ : ℚ))⁻¹ := by
    intro i _
    have hmono' : s ⟨0, by omega⟩ ≤ s i := by
      rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
      · have : i = (⟨0, by omega⟩ : Fin k) := Fin.ext h
        rw [this]
      · exact le_of_lt (hmono (by simp [Fin.lt_def]; omega))
    have h1 : (0:ℚ) < (s i : ℚ) := by
      have : 0 < s i := lt_of_lt_of_le hpos hmono'
      exact_mod_cast this
    have : (s ⟨0, by omega⟩ : ℚ) ≤ (s i : ℚ) := by exact_mod_cast hmono'
    gcongr
  have hone : ∃ i ∈ Finset.univ, ((s i : ℚ))⁻¹ < ((s ⟨0, by omega⟩ : ℚ))⁻¹ := by
    refine ⟨⟨1, by omega⟩, Finset.mem_univ _, ?_⟩
    have hlt : s ⟨0, by omega⟩ < s ⟨1, by omega⟩ := by
      apply hmono; simp [Fin.lt_def]
    have h1 : (0:ℚ) < (s ⟨1, by omega⟩ : ℚ) := by
      have : 0 < s ⟨1, by omega⟩ := lt_trans hpos hlt
      exact_mod_cast this
    have : (s ⟨0, by omega⟩ : ℚ) < (s ⟨1, by omega⟩ : ℚ) := by exact_mod_cast hlt
    gcongr
  have hsumlt : (1:ℚ) < (k : ℚ) * ((s ⟨0, by omega⟩ : ℚ))⁻¹ := by
    rw [← hsum]
    calc ∑ i : Fin k, ((s i : ℚ))⁻¹
        < ∑ _i : Fin k, ((s ⟨0, by omega⟩ : ℚ))⁻¹ := Finset.sum_lt_sum hle hone
      _ = (k : ℚ) * ((s ⟨0, by omega⟩ : ℚ))⁻¹ := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hs0k : s ⟨0, by omega⟩ < k := by
    have hkey : (s ⟨0, by omega⟩ : ℚ) < (k : ℚ) := by
      have h1 : (1:ℚ) * (s ⟨0, by omega⟩ : ℚ)
          < ((k : ℚ) * ((s ⟨0, by omega⟩ : ℚ))⁻¹) * (s ⟨0, by omega⟩ : ℚ) :=
        by exact mul_lt_mul_of_pos_right hsumlt h0
      rw [one_mul, inv_mul_cancel_right₀ (ne_of_gt h0)] at h1
      exact h1
    exact_mod_cast hkey
  have hlast := hgrow (k - 1) (by omega)
  omega
end PCI
namespace LemAGen
open Finset
variable {p : ℕ}
theorem val_add_of_neg [Fact (Nat.Prime p)] {x y : ℚ}
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hxy : x + y ≠ 0)
    (hx : padicValRat p x < 0) (hy : 0 ≤ padicValRat p y) :
    padicValRat p (x + y) = padicValRat p x := by
  have hne : padicValRat p x ≠ padicValRat p y := by omega
  rw [padicValRat.add_eq_min hxy hx0 hy0 hne]
  exact min_eq_left (by omega)
theorem val_sum_nonneg [Fact (Nat.Prime p)] {B : Finset ℕ} {f : ℕ → ℚ}
    (hpos : ∀ n ∈ B, 0 < f n) (hval : ∀ n ∈ B, 0 ≤ padicValRat p (f n)) :
    0 ≤ padicValRat p (∑ n ∈ B, f n) := by
  classical
  induction B using Finset.induction with
  | empty => simp
  | insert a B ha ih =>
      have hpos' : ∀ n ∈ B, 0 < f n := fun n hn => hpos n (mem_insert_of_mem hn)
      have hval' : ∀ n ∈ B, 0 ≤ padicValRat p (f n) := fun n hn =>
        hval n (mem_insert_of_mem hn)
      have hsum := ih hpos' hval'
      rw [Finset.sum_insert ha]
      rcases Finset.eq_empty_or_nonempty B with rfl | hB
      · simpa using hval a (mem_insert_self a _)
      · have hBpos : 0 < ∑ n ∈ B, f n := Finset.sum_pos hpos' hB
        have htot : f a + ∑ n ∈ B, f n ≠ 0 :=
          ne_of_gt (add_pos (hpos a (mem_insert_self a _)) hBpos)
        exact le_trans (le_min (hval a (mem_insert_self a _)) hsum)
          (padicValRat.min_le_padicValRat_add htot)
theorem sum_ne_one_of_val_neg [Fact (Nat.Prime p)] {A B : Finset ℕ} {f : ℕ → ℚ}
    (hApos : ∀ n ∈ A, 0 < f n) (hBpos : ∀ n ∈ B, 0 < f n) (hA : A.Nonempty)
    (hAval : padicValRat p (∑ n ∈ A, f n) < 0)
    (hBval : ∀ n ∈ B, 0 ≤ padicValRat p (f n)) :
    (∑ n ∈ A, f n) + (∑ n ∈ B, f n) ≠ 1 := by
  classical
  have hApos' : 0 < ∑ n ∈ A, f n := Finset.sum_pos hApos hA
  rcases Finset.eq_empty_or_nonempty B with rfl | hB
  · simp only [Finset.sum_empty, add_zero]
    intro h
    rw [h] at hAval
    simp only [padicValRat.one] at hAval
    omega
  · have hBpos' : 0 < ∑ n ∈ B, f n := Finset.sum_pos hBpos hB
    have hval := val_add_of_neg (p := p) (ne_of_gt hApos') (ne_of_gt hBpos')
      (ne_of_gt (add_pos hApos' hBpos')) hAval (val_sum_nonneg hBpos hBval)
    intro h
    rw [h] at hval
    simp only [padicValRat.one] at hval
    omega
theorem val_frac [Fact (Nat.Prime p)] {a b : ℕ} (hp : 1 < p)
    (ha : 0 < a) (hb : 0 < b) (hap : ¬ p ∣ a) (hbp : ¬ p ∣ b) :
    padicValRat p ((a : ℚ) / ((b : ℚ) * (p : ℚ))) = -1 := by
  have hpp : (0:ℚ) < p := by positivity
  have hane : (a : ℚ) ≠ 0 := by positivity
  have hbne : (b : ℚ) ≠ 0 := by positivity
  rw [padicValRat.div hane (by positivity), padicValRat.mul hbne (ne_of_gt hpp),
      padicValRat.of_nat, padicValRat.of_nat, padicValRat.of_nat,
      padicValNat.eq_zero_of_not_dvd hap, padicValNat.eq_zero_of_not_dvd hbp,
      padicValNat.self hp]
  simp
theorem lemA_gen {t : ℕ} [Fact (Nat.Prime p)] (ht : 1 ≤ t)
    (hp : t * (Nat.factorial t) < p)
    {T : Finset ℕ} (hTpos : ∀ n ∈ T, 0 < n)
    (hdvd : ∀ n ∈ T, p ∣ n → ∃ m, 1 ≤ m ∧ m ≤ t ∧ n = m * p)
    (hex : ∃ n ∈ T, p ∣ n) :
    ∑ n ∈ T, ((n : ℚ))⁻¹ ≠ 1 := by
  classical
  set L := Nat.factorial t with hLdef
  have hLpos : 0 < L := Nat.factorial_pos t
  have hp1 : 1 < p := by
    have : 1 ≤ t * L := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  have hppos : 0 < p := by omega
  have hpQ : (0:ℚ) < p := by exact_mod_cast hppos
  set A := T.filter (fun n => p ∣ n) with hAdef
  set B := T.filter (fun n => ¬ p ∣ n) with hBdef
  have hsplit : (∑ n ∈ A, ((n : ℚ))⁻¹) + (∑ n ∈ B, ((n : ℚ))⁻¹)
      = ∑ n ∈ T, ((n : ℚ))⁻¹ := Finset.sum_filter_add_sum_filter_not T _ _
  have hApos : ∀ n ∈ A, (0:ℚ) < ((n : ℚ))⁻¹ := by
    intro n hn
    have h1 := hTpos n (Finset.mem_of_mem_filter n hn)
    have h2 : (0:ℚ) < n := by exact_mod_cast h1
    exact inv_pos.mpr h2
  have hBpos : ∀ n ∈ B, (0:ℚ) < ((n : ℚ))⁻¹ := by
    intro n hn
    have h1 := hTpos n (Finset.mem_of_mem_filter n hn)
    have h2 : (0:ℚ) < n := by exact_mod_cast h1
    exact inv_pos.mpr h2
  have hBval : ∀ n ∈ B, 0 ≤ padicValRat p ((n : ℚ))⁻¹ := by
    intro n hn
    have hnd : ¬ p ∣ n := (Finset.mem_filter.mp hn).2
    rw [padicValRat.inv, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hnd]
    simp
  obtain ⟨n0, hn0T, hn0d⟩ := hex
  have hAne : A.Nonempty := ⟨n0, Finset.mem_filter.mpr ⟨hn0T, hn0d⟩⟩
  have hAcases : ∀ n ∈ A, ∃ m, 1 ≤ m ∧ m ≤ t ∧ n = m * p := by
    intro n hn
    obtain ⟨hnT, hnd⟩ := Finset.mem_filter.mp hn
    exact hdvd n hnT hnd
  have hAsub : A ⊆ (Finset.Icc 1 t).image (fun m => m * p) := by
    intro n hn
    obtain ⟨m, hm1, hmt, rfl⟩ := hAcases n hn
    exact Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm1, hmt⟩, rfl⟩
  have hcard : A.card ≤ t := by
    refine le_trans (Finset.card_le_card hAsub) ?_
    refine le_trans (Finset.card_image_le) ?_
    simp [Nat.card_Icc]
  have hw : ∀ n ∈ A, 0 < L * p / n ∧ L * p / n ≤ L
      ∧ ((n : ℚ))⁻¹ = ((L * p / n : ℕ) : ℚ) / ((L:ℚ) * (p:ℚ)) := by
    intro n hn
    obtain ⟨m, hm1, hmt, rfl⟩ := hAcases n hn
    have hmL : m ∣ L := Nat.dvd_factorial hm1 hmt
    have hmpos : 0 < m := hm1
    have hdiv : L * p / (m * p) = L / m := by
      rw [Nat.mul_div_mul_right _ _ hppos]
    have hLm : L / m * m = L := Nat.div_mul_cancel hmL
    refine ⟨?_, ?_, ?_⟩
    · rw [hdiv]; exact Nat.div_pos (Nat.le_of_dvd hLpos hmL) hmpos
    · rw [hdiv]; exact Nat.div_le_self _ _
    · rw [hdiv]
      have hmQ : (0:ℚ) < m := by exact_mod_cast hmpos
      have hcast : ((L / m : ℕ) : ℚ) = (L:ℚ) / (m:ℚ) := by
        rw [eq_div_iff (ne_of_gt hmQ)]
        exact_mod_cast hLm
      rw [hcast]
      have hLQ : (0:ℚ) < L := by exact_mod_cast hLpos
      push_cast
      field_simp
  have hterm : ∀ n ∈ A, ((n : ℚ))⁻¹ = ((L * p / n : ℕ) : ℚ) / ((L:ℚ) * (p:ℚ)) :=
    fun n hn => (hw n hn).2.2
  have hsumA : ∑ n ∈ A, ((n : ℚ))⁻¹
      = ((∑ n ∈ A, (L * p / n) : ℕ) : ℚ) / ((L:ℚ) * (p:ℚ)) := by
    rw [Finset.sum_congr rfl hterm]
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    push_cast
    ring
  set k := ∑ n ∈ A, (L * p / n) with hkdef
  have hkpos : 0 < k := Finset.sum_pos (fun n hn => (hw n hn).1) hAne
  have hkle : k ≤ t * L := by
    calc k ≤ A.card * L := Finset.sum_le_card_nsmul A _ L (fun n hn => (hw n hn).2.1)
      _ ≤ t * L := Nat.mul_le_mul_right _ hcard
  have hpk : ¬ p ∣ k := by
    intro h; have := Nat.le_of_dvd hkpos h; omega
  have hpL : ¬ p ∣ L := by
    intro h
    have := Nat.le_of_dvd hLpos h
    have : 1 * L ≤ t * L := Nat.mul_le_mul_right _ ht
    omega
  have hAval : padicValRat p (∑ n ∈ A, ((n : ℚ))⁻¹) < 0 := by
    rw [hsumA, val_frac hp1 hkpos hLpos hpk hpL]
    norm_num
  rw [← hsplit]
  exact sum_ne_one_of_val_neg hApos hBpos hAne hAval hBval
end LemAGen
namespace RuleB
open Finset
variable {p : ℕ}
theorem val_add_of_lt [Fact (Nat.Prime p)] {x y : ℚ}
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hxy : x + y ≠ 0)
    (hlt : padicValRat p x < padicValRat p y) :
    padicValRat p (x + y) = padicValRat p x := by
  have hne : padicValRat p x ≠ padicValRat p y := by omega
  rw [padicValRat.add_eq_min hxy hx0 hy0 hne]
  exact min_eq_left (by omega)
theorem val_sum_ge [Fact (Nat.Prime p)] {B : Finset ℕ} {f : ℕ → ℚ} {c : ℤ}
    (hc : c ≤ 0) (hpos : ∀ n ∈ B, 0 < f n) (hval : ∀ n ∈ B, c ≤ padicValRat p (f n)) :
    c ≤ padicValRat p (∑ n ∈ B, f n) := by
  classical
  induction B using Finset.induction with
  | empty => simpa using hc
  | insert a B ha ih =>
      have hpos' : ∀ n ∈ B, 0 < f n := fun n hn => hpos n (mem_insert_of_mem hn)
      have hval' : ∀ n ∈ B, c ≤ padicValRat p (f n) := fun n hn =>
        hval n (mem_insert_of_mem hn)
      have hsum := ih hpos' hval'
      rw [Finset.sum_insert ha]
      rcases Finset.eq_empty_or_nonempty B with rfl | hB
      · simpa using hval a (mem_insert_self a _)
      · have hBpos : 0 < ∑ n ∈ B, f n := Finset.sum_pos hpos' hB
        have htot : f a + ∑ n ∈ B, f n ≠ 0 :=
          ne_of_gt (add_pos (hpos a (mem_insert_self a _)) hBpos)
        exact le_trans (le_min (hval a (mem_insert_self a _)) hsum)
          (padicValRat.min_le_padicValRat_add htot)
theorem sum_ne_one_of_val_lt [Fact (Nat.Prime p)] {A B : Finset ℕ} {f : ℕ → ℚ} {c : ℤ}
    (hApos : ∀ n ∈ A, 0 < f n) (hBpos : ∀ n ∈ B, 0 < f n) (hA : A.Nonempty)
    (hAval : padicValRat p (∑ n ∈ A, f n) = c) (hc : c < 0)
    (hBval : ∀ n ∈ B, c < padicValRat p (f n)) :
    (∑ n ∈ A, f n) + (∑ n ∈ B, f n) ≠ 1 := by
  classical
  have hApos' : 0 < ∑ n ∈ A, f n := Finset.sum_pos hApos hA
  rcases Finset.eq_empty_or_nonempty B with rfl | hB
  · simp only [Finset.sum_empty, add_zero]
    intro h
    rw [h] at hAval
    simp only [padicValRat.one] at hAval
    omega
  · have hBpos' : 0 < ∑ n ∈ B, f n := Finset.sum_pos hBpos hB
    have hBge : c + 1 ≤ padicValRat p (∑ n ∈ B, f n) :=
      val_sum_ge (by omega) hBpos (fun n hn => by have := hBval n hn; omega)
    have hlt : padicValRat p (∑ n ∈ A, f n) < padicValRat p (∑ n ∈ B, f n) := by
      omega
    have hval := val_add_of_lt (p := p) (ne_of_gt hApos') (ne_of_gt hBpos')
      (ne_of_gt (add_pos hApos' hBpos')) hlt
    intro h
    rw [h] at hval
    simp only [padicValRat.one] at hval
    omega
theorem ruleB {q e M : ℕ} [Fact (Nat.Prime q)] (he : 1 ≤ e)
    {T : Finset ℕ} (hTpos : ∀ n ∈ T, 0 < n) (hTle : ∀ n ∈ T, n ≤ M)
    (hhi : M < 2 * q ^ e)
    (hsum : ∑ n ∈ T, ((n : ℚ))⁻¹ = 1) :
    q ^ e ∉ T := by
  classical
  intro hx
  have hq : Nat.Prime q := Fact.out
  have hq1 : 1 < q := hq.one_lt
  have hxpos : 0 < q ^ e := pow_pos (by omega) e
  have hpvx : padicValNat q (q ^ e) = e := by
    exact padicValNat.prime_pow e
  have hother : ∀ n ∈ T.erase (q ^ e), padicValNat q n < e := by
    intro n hn
    obtain ⟨hne, hnT⟩ := Finset.mem_erase.mp hn
    by_contra hc
    push Not at hc
    have hdvd : q ^ e ∣ n :=
      dvd_trans (pow_dvd_pow q hc) (pow_padicValNat_dvd)
    obtain ⟨j, hj⟩ := hdvd
    have hnpos := hTpos n hnT
    have hnle := hTle n hnT
    have hj2 : 2 ≤ j := by
      rcases Nat.lt_or_ge j 2 with h | h
      · interval_cases j <;> simp_all
      · exact h
    have : q ^ e * 2 ≤ q ^ e * j := Nat.mul_le_mul_left _ hj2
    omega
  have hsplit : ((q ^ e : ℕ) : ℚ)⁻¹ + ∑ n ∈ T.erase (q ^ e), ((n : ℚ))⁻¹
      = ∑ n ∈ T, ((n : ℚ))⁻¹ := by
    simp [hx]
  refine sum_ne_one_of_val_lt (p := q) (A := ({q ^ e} : Finset ℕ))
    (B := T.erase (q ^ e)) (f := fun n => ((n : ℚ))⁻¹) (c := -(e : ℤ))
    ?_ ?_ ⟨q ^ e, Finset.mem_singleton_self _⟩ ?_ (by omega) ?_ ?_
  · intro n hn
    rw [Finset.mem_singleton] at hn
    subst hn
    have : (0:ℚ) < ((q ^ e : ℕ) : ℚ) := by exact_mod_cast hxpos
    exact inv_pos.mpr this
  · intro n hn
    have := hTpos n (Finset.mem_of_mem_erase hn)
    have h2 : (0:ℚ) < (n : ℚ) := by exact_mod_cast this
    exact inv_pos.mpr h2
  · rw [Finset.sum_singleton, padicValRat.inv, padicValRat.of_nat, hpvx]
  · intro n hn
    have hlt := hother n hn
    have hnpos := hTpos n (Finset.mem_of_mem_erase hn)
    have h2 : (0:ℚ) < (n : ℚ) := by exact_mod_cast hnpos
    rw [padicValRat.inv, padicValRat.of_nat]
    omega
  · rw [Finset.sum_singleton, hsplit]
    exact hsum
end RuleB
namespace StepAB
open Finset
theorem setup {k : ℕ} (hk : 2 ≤ k) (s : Fin k → ℕ) (hmono : StrictMono s)
    (h1 : 1 < s ⟨0, by omega⟩) (hsum : ∑ i : Fin k, ((s i : ℚ))⁻¹ = 1) :
    (∀ x ∈ Finset.image s Finset.univ, 0 < x) ∧
    (∀ x ∈ Finset.image s Finset.univ, x ≤ s ⟨k - 1, by omega⟩) ∧
    (∑ x ∈ Finset.image s Finset.univ, ((x : ℚ))⁻¹ = 1) := by
  classical
  have hmono_le : ∀ i : Fin k, s ⟨0, by omega⟩ ≤ s i := by
    intro i
    rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
    · have : i = (⟨0, by omega⟩ : Fin k) := Fin.ext h
      rw [this]
    · exact le_of_lt (hmono (by simp [Fin.lt_def]; omega))
  have hle_last : ∀ i : Fin k, s i ≤ s ⟨k - 1, by omega⟩ := by
    intro i
    rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt i.isLt) with h | h
    · have : i = (⟨k - 1, by omega⟩ : Fin k) := Fin.ext h
      rw [this]
    · exact le_of_lt (hmono (by simp [Fin.lt_def]; omega))
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
    have := hmono_le i; omega
  · intro x hx
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
    have := hle_last i; omega
  · rw [Finset.sum_image (hmono.injective.injOn)]; exact hsum
theorem notTermA {p t n : ℕ} (hp : Nat.Prime p) (ht : 1 ≤ t)
    (hpf : t * Nat.factorial t < p) {a : ℕ} (hna : n = a * p)
    {k : ℕ} (hk : 2 ≤ k) (s : Fin k → ℕ) (hmono : StrictMono s)
    (h1 : 1 < s ⟨0, by omega⟩) (hsum : ∑ i : Fin k, ((s i : ℚ))⁻¹ = 1)
    (hhi : s ⟨k - 1, by omega⟩ < (t + 1) * p) :
    ∀ i, s i ≠ n := by
  classical
  obtain ⟨hTpos, hTle, hsumT⟩ := setup hk s hmono h1 hsum
  have hno : ¬ ∃ x ∈ Finset.image s Finset.univ, p ∣ x := by
    have : Fact (Nat.Prime p) := ⟨hp⟩
    intro hex
    refine LemAGen.lemA_gen (p := p) (t := t) ht hpf hTpos ?_ hex hsumT
    intro x hx hdvd
    obtain ⟨j, hj⟩ := hdvd
    have hxle := hTle x hx
    have hxpos := hTpos x hx
    have hjt : j ≤ t := by
      by_contra hc
      push Not at hc
      have hmul : p * (t + 1) ≤ p * j := Nat.mul_le_mul_left _ hc
      have e1 : p * (t + 1) = (t + 1) * p := Nat.mul_comm _ _
      omega
    have hj1 : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with rfl | hpp
      · simp at hj; omega
      · exact hpp
    exact ⟨j, hj1, hjt, by rw [hj]; ring⟩
  intro i hi
  refine hno ⟨n, ?_, ⟨a, by rw [hna]; ring⟩⟩
  rw [← hi]; exact Finset.mem_image_of_mem s (Finset.mem_univ i)
theorem notTermB {q e n : ℕ} (hq : Nat.Prime q) (he : 1 ≤ e) (hn : n = q ^ e)
    {k : ℕ} (hk : 2 ≤ k) (s : Fin k → ℕ) (hmono : StrictMono s)
    (h1 : 1 < s ⟨0, by omega⟩) (hsum : ∑ i : Fin k, ((s i : ℚ))⁻¹ = 1)
    (hhi : s ⟨k - 1, by omega⟩ < 2 * n) :
    ∀ i, s i ≠ n := by
  classical
  obtain ⟨hTpos, hTle, hsumT⟩ := setup hk s hmono h1 hsum
  have : Fact (Nat.Prime q) := ⟨hq⟩
  rw [hn] at hhi
  have hno := RuleB.ruleB (q := q) (e := e) (M := s ⟨k - 1, by omega⟩) he
    hTpos hTle hhi hsumT
  intro i hi
  refine hno ?_
  rw [← hn, ← hi]; exact Finset.mem_image_of_mem s (Finset.mem_univ i)
theorem gap_of_excl {n k : ℕ} (hk : 2 ≤ k) (s : Fin k → ℕ)
    (hmono : StrictMono s) (h1 : 1 < s ⟨0, by omega⟩)
    (hsum : ∑ i : Fin k, ((s i : ℚ))⁻¹ = 1)
    (hlo : n + 2 ≤ s ⟨k - 1, by omega⟩)
    (hint : s ⟨k - 1, by omega⟩ ≤ 2 * n + 1)
    (hexn : ∀ i, s i ≠ n) (hexn1 : ∀ i, s i ≠ n + 1) :
    3 ≤ PCI.max_gap k s := by
  have hs0 : s ⟨0, by omega⟩ ≤ n := by
    have := PCI.two_mul_first_le_last hk s hmono (by omega) hsum
    omega
  exact PCI.gap_three_of_two_missing hk s hs0 (by omega) hexn hexn1
theorem max_prime_pow {q e : ℕ} (hq : Nat.Prime q) (he : 1 ≤ e)
    {k : ℕ} (hk : 2 ≤ k) (s : Fin k → ℕ) (hmono : StrictMono s)
    (h1 : 1 < s ⟨0, by omega⟩) (hsum : ∑ i : Fin k, ((s i : ℚ))⁻¹ = 1)
    (hM : s ⟨k - 1, by omega⟩ = q ^ e) : False := by
  have hpos : 0 < q ^ e := pow_pos hq.pos e
  have hno := notTermB (q := q) (e := e) (n := q ^ e) hq he rfl hk s hmono h1 hsum
    (by omega)
  exact hno ⟨k - 1, by omega⟩ hM
end StepAB
namespace Base
theorem base_gap {k : ℕ} (hk : 2 ≤ k) (s : Fin k → ℕ)
    (hmono : StrictMono s) (h1 : 1 < s ⟨0, by omega⟩)
    (hsum : ∑ i : Fin k, ((s i : ℚ))⁻¹ = 1)
    (hhi : s ⟨k - 1, by omega⟩ ≤ 8) :
    3 ≤ PCI.max_gap k s := by
  have h2 := PCI.two_mul_first_le_last hk s hmono (by omega) hsum
  by_cases c4 : s ⟨k - 1, by omega⟩ = 4
  · exact (StepAB.max_prime_pow (q := 2) (e := 2) (by norm_num) (by norm_num)
      hk s hmono h1 hsum (by norm_num [c4])).elim
  by_cases c5 : s ⟨k - 1, by omega⟩ = 5
  · exact (StepAB.max_prime_pow (q := 5) (e := 1) (by norm_num) (by norm_num)
      hk s hmono h1 hsum (by norm_num [c5])).elim
  by_cases c7 : s ⟨k - 1, by omega⟩ = 7
  · exact (StepAB.max_prime_pow (q := 7) (e := 1) (by norm_num) (by norm_num)
      hk s hmono h1 hsum (by norm_num [c7])).elim
  by_cases c8 : s ⟨k - 1, by omega⟩ = 8
  · exact (StepAB.max_prime_pow (q := 2) (e := 3) (by norm_num) (by norm_num)
      hk s hmono h1 hsum (by norm_num [c8])).elim
  refine StepAB.gap_of_excl (n := 4) hk s hmono h1 hsum (by omega) (by omega) ?_ ?_
  · exact StepAB.notTermB (q := 2) (e := 2) (n := 4) (by norm_num) (by norm_num)
      (by norm_num) hk s hmono h1 hsum (by omega)
  · exact StepAB.notTermA (p := 5) (t := 1) (n := 5) (a := 1) (by norm_num)
      (by norm_num) (by norm_num [Nat.factorial]) (by norm_num) hk s hmono h1 hsum
      (by omega)
end Base
namespace LowLadder
theorem low_gap {k : ℕ} (hk : 2 ≤ k) (s : Fin k → ℕ)
    (hmono : StrictMono s) (h1 : 1 < s ⟨0, by omega⟩)
    (hsum : ∑ i : Fin k, ((s i : ℚ))⁻¹ = 1)
    (hlo : 9 ≤ s ⟨k - 1, by omega⟩)
    (hhi : s ⟨k - 1, by omega⟩ ≤ 38) :
    3 ≤ PCI.max_gap k s := by
  by_cases c0 : s ⟨k - 1, by omega⟩ ≤ 15
  · refine StepAB.gap_of_excl (n := 7) hk s hmono h1 hsum (by omega) (by omega) ?_ ?_
    · exact StepAB.notTermA (p := 7) (t := 2) (n := 7) (a := 1) (by norm_num) (by norm_num)
        (by norm_num [Nat.factorial]) (by norm_num) hk s hmono h1 hsum (by omega)
    · exact StepAB.notTermB (q := 2) (e := 3) (n := 8) (by norm_num) (by norm_num) (by norm_num)
        hk s hmono h1 hsum (by omega)
  push Not at c0
  by_cases c1 : s ⟨k - 1, by omega⟩ ≤ 20
  · refine StepAB.gap_of_excl (n := 13) hk s hmono h1 hsum (by omega) (by omega) ?_ ?_
    · exact StepAB.notTermA (p := 13) (t := 2) (n := 13) (a := 1) (by norm_num) (by norm_num)
        (by norm_num [Nat.factorial]) (by norm_num) hk s hmono h1 hsum (by omega)
    · exact StepAB.notTermA (p := 7) (t := 2) (n := 14) (a := 2) (by norm_num) (by norm_num)
        (by norm_num [Nat.factorial]) (by norm_num) hk s hmono h1 hsum (by omega)
  push Not at c1
  by_cases c2 : s ⟨k - 1, by omega⟩ ≤ 31
  · refine StepAB.gap_of_excl (n := 16) hk s hmono h1 hsum (by omega) (by omega) ?_ ?_
    · exact StepAB.notTermB (q := 2) (e := 4) (n := 16) (by norm_num) (by norm_num) (by norm_num)
        hk s hmono h1 hsum (by omega)
    · exact StepAB.notTermA (p := 17) (t := 2) (n := 17) (a := 1) (by norm_num) (by norm_num)
        (by norm_num [Nat.factorial]) (by norm_num) hk s hmono h1 hsum (by omega)
  push Not at c2
  by_cases c3 : s ⟨k - 1, by omega⟩ ≤ 38
  · refine StepAB.gap_of_excl (n := 26) hk s hmono h1 hsum (by omega) (by omega) ?_ ?_
    · exact StepAB.notTermA (p := 13) (t := 2) (n := 26) (a := 2) (by norm_num) (by norm_num)
        (by norm_num [Nat.factorial]) (by norm_num) hk s hmono h1 hsum (by omega)
    · exact StepAB.notTermB (q := 3) (e := 3) (n := 27) (by norm_num) (by norm_num) (by norm_num)
        hk s hmono h1 hsum (by omega)
  push Not at c3
  omega
end LowLadder
namespace StepA
open Finset
theorem step_gap {p q n a b tp tq : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q)
    (htp : 1 ≤ tp) (htq : 1 ≤ tq)
    (hpf : tp * Nat.factorial tp < p) (hqf : tq * Nat.factorial tq < q)
    (hna : n = a * p) (hnb : n + 1 = b * q)
    {k : ℕ} (hk : 2 ≤ k) (s : Fin k → ℕ)
    (hmono : StrictMono s) (h1 : 1 < s ⟨0, by omega⟩)
    (hsum : ∑ i : Fin k, ((s i : ℚ))⁻¹ = 1)
    (hlo : n + 2 ≤ s ⟨k - 1, by omega⟩)
    (hhip : s ⟨k - 1, by omega⟩ < (tp + 1) * p)
    (hhiq : s ⟨k - 1, by omega⟩ < (tq + 1) * q)
    (hint : s ⟨k - 1, by omega⟩ ≤ 2 * n + 1) :
    3 ≤ PCI.max_gap k s := by
  exact StepAB.gap_of_excl hk s hmono h1 hsum hlo hint
    (StepAB.notTermA hp htp hpf hna hk s hmono h1 hsum hhip)
    (StepAB.notTermA hq htq hqf hnb hk s hmono h1 hsum hhiq)
end StepA
namespace Ladder
theorem ladder_gap {k : ℕ} (hk : 2 ≤ k) (s : Fin k → ℕ)
    (hmono : StrictMono s) (h1 : 1 < s ⟨0, by omega⟩)
    (hsum : ∑ i : Fin k, ((s i : ℚ))⁻¹ = 1)
    (hlo : 39 ≤ s ⟨k - 1, by omega⟩)
    (hhi : s ⟨k - 1, by omega⟩ ≤ 382613443) :
    3 ≤ PCI.max_gap k s := by
  by_cases c0 : s ⟨k - 1, by omega⟩ ≤ 75
  · exact StepA.step_gap (p := 37) (q := 19) (n := 37) (a := 1) (b := 2) (tp := 3) (tq := 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])
      (by norm_num) (by norm_num) hk s hmono h1 hsum
      (by omega) (by omega) (by omega) (by omega)
  push Not at c0
  by_cases c1 : s ⟨k - 1, by omega⟩ ≤ 147
  · exact StepA.step_gap (p := 73) (q := 37) (n := 73) (a := 1) (b := 2) (tp := 3) (tq := 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])
      (by norm_num) (by norm_num) hk s hmono h1 hsum
      (by omega) (by omega) (by omega) (by omega)
  push Not at c1
  by_cases c2 : s ⟨k - 1, by omega⟩ ≤ 211
  · exact StepA.step_gap (p := 53) (q := 107) (n := 106) (a := 2) (b := 1) (tp := 3) (tq := 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])
      (by norm_num) (by norm_num) hk s hmono h1 hsum
      (by omega) (by omega) (by omega) (by omega)
  push Not at c2
  by_cases c3 : s ⟨k - 1, by omega⟩ ≤ 387
  · exact StepA.step_gap (p := 193) (q := 97) (n := 193) (a := 1) (b := 2) (tp := 4) (tq := 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])
      (by norm_num) (by norm_num) hk s hmono h1 hsum
      (by omega) (by omega) (by omega) (by omega)
  push Not at c3
  by_cases c4 : s ⟨k - 1, by omega⟩ ≤ 765
  · exact StepA.step_gap (p := 191) (q := 383) (n := 382) (a := 2) (b := 1) (tp := 4) (tq := 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])
      (by norm_num) (by norm_num) hk s hmono h1 hsum
      (by omega) (by omega) (by omega) (by omega)
  push Not at c4
  by_cases c5 : s ⟨k - 1, by omega⟩ ≤ 1515
  · exact StepA.step_gap (p := 757) (q := 379) (n := 757) (a := 1) (b := 2) (tp := 5) (tq := 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])
      (by norm_num) (by norm_num) hk s hmono h1 hsum
      (by omega) (by omega) (by omega) (by omega)
  push Not at c5
  by_cases c6 : s ⟨k - 1, by omega⟩ ≤ 2973
  · exact StepA.step_gap (p := 743) (q := 1487) (n := 1486) (a := 2) (b := 1) (tp := 5) (tq := 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])
      (by norm_num) (by norm_num) hk s hmono h1 hsum
      (by omega) (by omega) (by omega) (by omega)
  push Not at c6
  by_cases c7 : s ⟨k - 1, by omega⟩ ≤ 5925
  · exact StepA.step_gap (p := 1481) (q := 2963) (n := 2962) (a := 2) (b := 1) (tp := 5) (tq := 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])
      (by norm_num) (by norm_num) hk s hmono h1 hsum
      (by omega) (by omega) (by omega) (by omega)
  push Not at c7
  by_cases c8 : s ⟨k - 1, by omega⟩ ≤ 11757
  · exact StepA.step_gap (p := 2939) (q := 5879) (n := 5878) (a := 2) (b := 1) (tp := 5) (tq := 6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])
      (by norm_num) (by norm_num) hk s hmono h1 hsum
      (by omega) (by omega) (by omega) (by omega)
  push Not at c8
  by_cases c9 : s ⟨k - 1, by omega⟩ ≤ 23465
  · exact StepA.step_gap (p := 3911) (q := 5867) (n := 11733) (a := 3) (b := 2) (tp := 5) (tq := 6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])
      (by norm_num) (by norm_num) hk s hmono h1 hsum
      (by omega) (by omega) (by omega) (by omega)
  push Not at c9
  by_cases c10 : s ⟨k - 1, by omega⟩ ≤ 46797
  · exact StepA.step_gap (p := 11699) (q := 23399) (n := 23398) (a := 2) (b := 1) (tp := 6) (tq := 6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])
      (by norm_num) (by norm_num) hk s hmono h1 hsum
      (by omega) (by omega) (by omega) (by omega)
  push Not at c10
  by_cases c11 : s ⟨k - 1, by omega⟩ ≤ 93485
  · exact StepA.step_gap (p := 23371) (q := 15581) (n := 46742) (a := 2) (b := 3) (tp := 6) (tq := 6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])
      (by norm_num) (by norm_num) hk s hmono h1 hsum
      (by omega) (by omega) (by omega) (by omega)
  push Not at c11
  by_cases c12 : s ⟨k - 1, by omega⟩ ≤ 186907
  · exact StepA.step_gap (p := 31151) (q := 46727) (n := 93453) (a := 3) (b := 2) (tp := 6) (tq := 7)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])
      (by norm_num) (by norm_num) hk s hmono h1 hsum
      (by omega) (by omega) (by omega) (by omega)
  push Not at c12
  by_cases c13 : s ⟨k - 1, by omega⟩ ≤ 373783
  · exact StepA.step_gap (p := 62297) (q := 46723) (n := 186891) (a := 3) (b := 4) (tp := 7) (tq := 7)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])
      (by norm_num) (by norm_num) hk s hmono h1 hsum
      (by omega) (by omega) (by omega) (by omega)
  push Not at c13
  by_cases c14 : s ⟨k - 1, by omega⟩ ≤ 747555
  · exact StepA.step_gap (p := 373777) (q := 186889) (n := 373777) (a := 1) (b := 2) (tp := 8) (tq := 7)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])
      (by norm_num) (by norm_num) hk s hmono h1 hsum
      (by omega) (by omega) (by omega) (by omega)
  push Not at c14
  by_cases c15 : s ⟨k - 1, by omega⟩ ≤ 1494645
  · exact StepA.step_gap (p := 373661) (q := 747323) (n := 747322) (a := 2) (b := 1) (tp := 8) (tq := 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])
      (by norm_num) (by norm_num) hk s hmono h1 hsum
      (by omega) (by omega) (by omega) (by omega)
  push Not at c15
  by_cases c16 : s ⟨k - 1, by omega⟩ ≤ 2989287
  · exact StepA.step_gap (p := 1494643) (q := 373661) (n := 1494643) (a := 1) (b := 4) (tp := 8) (tq := 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])
      (by norm_num) (by norm_num) hk s hmono h1 hsum
      (by omega) (by omega) (by omega) (by omega)
  push Not at c16
  by_cases c17 : s ⟨k - 1, by omega⟩ ≤ 5978453
  · exact StepA.step_gap (p := 1494613) (q := 996409) (n := 2989226) (a := 2) (b := 3) (tp := 8) (tq := 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])
      (by norm_num) (by norm_num) hk s hmono h1 hsum
      (by omega) (by omega) (by omega) (by omega)
  push Not at c17
  by_cases c18 : s ⟨k - 1, by omega⟩ ≤ 11956903
  · exact StepA.step_gap (p := 1992817) (q := 1494613) (n := 5978451) (a := 3) (b := 4) (tp := 8) (tq := 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])
      (by norm_num) (by norm_num) hk s hmono h1 hsum
      (by omega) (by omega) (by omega) (by omega)
  push Not at c18
  by_cases c19 : s ⟨k - 1, by omega⟩ ≤ 23913453
  · exact StepA.step_gap (p := 5978363) (q := 11956727) (n := 11956726) (a := 2) (b := 1) (tp := 9) (tq := 9)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])
      (by norm_num) (by norm_num) hk s hmono h1 hsum
      (by omega) (by omega) (by omega) (by omega)
  push Not at c19
  by_cases c20 : s ⟨k - 1, by omega⟩ ≤ 47826903
  · exact StepA.step_gap (p := 23913451) (q := 5978363) (n := 23913451) (a := 1) (b := 4) (tp := 9) (tq := 9)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])
      (by norm_num) (by norm_num) hk s hmono h1 hsum
      (by omega) (by omega) (by omega) (by omega)
  push Not at c20
  by_cases c21 : s ⟨k - 1, by omega⟩ ≤ 95653443
  · exact StepA.step_gap (p := 47826721) (q := 23913361) (n := 47826721) (a := 1) (b := 2) (tp := 10) (tq := 9)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])
      (by norm_num) (by norm_num) hk s hmono h1 hsum
      (by omega) (by omega) (by omega) (by omega)
  push Not at c21
  by_cases c22 : s ⟨k - 1, by omega⟩ ≤ 191306775
  · exact StepA.step_gap (p := 95653387) (q := 23913347) (n := 95653387) (a := 1) (b := 4) (tp := 10) (tq := 9)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])
      (by norm_num) (by norm_num) hk s hmono h1 hsum
      (by omega) (by omega) (by omega) (by omega)
  push Not at c22
  by_cases c23 : s ⟨k - 1, by omega⟩ ≤ 382613443
  · exact StepA.step_gap (p := 63768907) (q := 95653361) (n := 191306721) (a := 3) (b := 2) (tp := 10) (tq := 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])
      (by norm_num) (by norm_num) hk s hmono h1 hsum
      (by omega) (by omega) (by omega) (by omega)
  push Not at c23
  omega
end Ladder
namespace Main
theorem erdos287_below {k : ℕ} (hk : 2 ≤ k) (s : Fin k → ℕ)
    (hmono : StrictMono s) (h1 : 1 < s ⟨0, by omega⟩)
    (hsum : ∑ i : Fin k, ((s i : ℚ))⁻¹ = 1)
    (hhi : s ⟨k - 1, by omega⟩ ≤ 382613443) :
    3 ≤ PCI.max_gap k s := by
  by_cases c1 : s ⟨k - 1, by omega⟩ ≤ 8
  · exact Base.base_gap hk s hmono h1 hsum c1
  push Not at c1
  by_cases c2 : s ⟨k - 1, by omega⟩ ≤ 38
  · exact LowLadder.low_gap hk s hmono h1 hsum (by omega) c2
  push Not at c2
  exact Ladder.ladder_gap hk s hmono h1 hsum (by omega) hhi
end Main
theorem bound (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ)
    (hm : StrictMono s) (hfirst : 1 < s ⟨0,by omega⟩)
    (hs : ∑ i, 1/(s i:ℝ) = 1)
    (hhi : s ⟨k-1,by omega⟩ ≤ 382613443) : 3 ≤ Erdos287.max_gap k s := by
  refine Main.erdos287_below hk s hm hfirst ?_ hhi
  apply Rat.cast_injective (α := ℝ)
  simpa only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, Rat.cast_one, one_div] using hs
end LtsPrefix
