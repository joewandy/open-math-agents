import OMAReductions.R_Erdos287_erdos_287_R3
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-!
Finite part of Erdős 287. Each witness decodes to a Pratt certificate and a
prime-power window. The final block uses a distinct multiplier of six. The
base range, the overlaps and the endpoint are checked in this file.
-/
-- Credit: @joewandy
-- Erdős 287, finite range. Zed-Rez for the initial segment; the later
-- prime-power windows use two forced omissions and a harmonic bound.
/- For maxima up to 382613443, adjacent exclusions force a gap. -/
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
open Finset
namespace Gap287
noncomputable def mass (s : Finset ℕ) : ℝ := ∑ n ∈ s, 1 / (n : ℝ)
private def Vanishes (p : ℕ) (x : ℝ) : Prop :=
  ∃ b a : ℕ, ¬p ∣ b ∧ b * x = ((p * a : ℕ) : ℝ)
private lemma vanish_add {p : ℕ} (hp : p.Prime) {x y : ℝ}
    (hx : Vanishes p x) (hy : Vanishes p y) : Vanishes p (x + y) := by
  obtain ⟨b,a,hb,h⟩ := hx
  obtain ⟨d,c,hd,g⟩ := hy
  refine ⟨b*d, a*d + c*b, fun h' => (hp.dvd_mul.mp h').elim hb hd, ?_⟩
  push_cast at *
  linear_combination (d:ℝ) * h + (b:ℝ) * g
private lemma vanish_sum {p : ℕ} (hp : p.Prime) {s : Finset ℕ} {f : ℕ → ℝ}
    (h : ∀ n ∈ s, Vanishes p (f n)) : Vanishes p (∑ n ∈ s, f n) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,0,hp.not_dvd_one,by simp⟩
  | @insert n s hn ih =>
    rw [sum_insert hn]
    exact vanish_add hp (h n (mem_insert_self ..)) (ih (fun i hi => h i (mem_insert_of_mem hi)))
private lemma vanish_term {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (e D : ℕ)
    (hd : ¬p^e ∣ n) : Vanishes p ((p:ℝ)^e * D * (1 / n)) := by
  induction e generalizing n with
  | zero => simp at hd
  | succ e ih =>
    by_cases h : p ∣ n
    · obtain ⟨m,rfl⟩ := h
      have hm : 0 < m := Nat.pos_of_mul_pos_left hn
      rw [pow_succ', Nat.mul_dvd_mul_iff_left hp.pos] at hd
      convert ih hm hd using 1
      have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
      push_cast
      field_simp
      ring
    · refine ⟨n,p^e*D,h,?_⟩
      push_cast
      rw [pow_succ]
      field_simp
theorem row_dvd {s : Finset ℕ} (hs : mass s = 1) (hpos : ∀ n ∈ s, 0 < n)
    {p e D : ℕ} (hp : p.Prime) (he : 0 < e)
    (hD : ∀ n ∈ s, p^e ∣ n → n / p^e ∣ D) :
    p ∣ ∑ n ∈ s.filter (fun n => p^e ∣ n), D / (n / p^e) := by
  let d := p^e
  let A := s.filter (fun n => d ∣ n)
  let T := ∑ n ∈ A, D / (n / d)
  have link (n : ℕ) (hn : n ∈ A) : D / (n/d) * n = d * D := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hn
    have hdiv : n / d ∣ D := hD n h₁ h₂
    calc
      _ = D / (n/d) * ((n/d) * d) :=
        congrArg (D / (n/d) * ·) (Nat.div_mul_cancel (mem_filter.mp hn).2).symm
      _ = d * D := by rw [← mul_assoc, Nat.div_mul_cancel hdiv, mul_comm]
  let f (n : ℕ) : ℝ := (p:ℝ)^e * D * (1 / n)
  have eqT : ∑ n ∈ A, f n = T := by
    simp only [T, Nat.cast_sum]
    refine sum_congr rfl fun n hn => ?_
    have h : (0:ℝ) < n := by exact_mod_cast hpos n (mem_filter.mp hn).1
    dsimp [f]
    rw [← mul_div_assoc, mul_one, div_eq_iff h.ne', eq_comm]
    exact_mod_cast link n hn
  have eqS : ∑ n ∈ s, f n = ((d * D : ℕ) : ℝ) := by
    simp only [f, ← mul_sum, show ∑ n ∈ s, 1 / (n:ℝ) = 1 from hs, mul_one,
      Nat.cast_mul, d, Nat.cast_pow]
  have rem := vanish_sum (f := f) (s := s.filter (fun n => ¬ d ∣ n)) hp
    (fun n hn => vanish_term hp (hpos n (mem_filter.mp hn).1) e D (mem_filter.mp hn).2)
  obtain ⟨b,a,hb,h⟩ := rem
  have split := sum_filter_add_sum_filter_not s (fun n => d ∣ n) f
  rw [eqT, eqS] at split
  have hrel : b*T+p*a=b*(d*D) := by
    have ht : (b:ℝ)*T+↑(p*a : ℕ)=b*↑(d*D : ℕ) := by
      rw [← h, ← mul_add, split]
    exact_mod_cast ht
  have dv : p ∣ b * (d * D) := dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_left (dvd_pow_self p (ne_of_gt he)) D) b
  rw [← hrel] at dv
  have ht : p ∣ T := (hp.dvd_mul.mp
    ((Nat.dvd_add_iff_left (dvd_mul_right p a)).mpr dv)).resolve_left hb
  exact ht
theorem absent {s : Finset ℕ} (hs : mass s = 1) (hpos : ∀ n ∈ s, 0 < n)
    {p e K : ℕ} (hp : p.Prime) (he : 0 < e)
    (hK : ∀ n ∈ s, n < p^e * (K+1))
    (hsmall : K * K.factorial < p) :
    ∀ n ∈ s, ¬p^e ∣ n := by
  let d := p^e
  let D := K.factorial
  let A := s.filter (fun n => d ∣ n)
  have dpos : 0 < d := pow_pos hp.pos _
  have Dpos : 0 < D := Nat.factorial_pos K
  have bounds (n : ℕ) (hn : n ∈ A) : n/d ∈ Icc 1 K := by
    obtain ⟨hn',hd⟩ := mem_filter.mp hn
    exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le dpos).2 (by
      rw [one_mul]; exact Nat.le_of_dvd (hpos _ hn') hd),
      Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul dpos).mpr (by
        rw [Nat.mul_comm]; exact hK _ hn'))⟩
  have inj : Set.InjOn (fun n => n/d) ↑A := by
    intro a ha b hb hab
    change a/d = b/d at hab
    rw [← Nat.div_mul_cancel (show d ∣ a from (mem_filter.mp ha).2),
        ← Nat.div_mul_cancel (show d ∣ b from (mem_filter.mp hb).2), hab]
  have ca : A.card ≤ K := by
    simpa using card_le_card_of_injOn (fun n => n/d) (fun n => bounds n) inj
  let T := ∑ n ∈ A, D / (n / d)
  have thin : T < p := calc
    T ≤ A.card * D := by
      simpa using sum_le_card_nsmul A (fun n => D / (n / d)) D (fun _ _ => Nat.div_le_self ..)
    _ ≤ K * D := Nat.mul_le_mul_right _ ca
    _ < p := hsmall
  have ht : p ∣ T := row_dvd hs hpos hp he (fun n hn hd => by
    obtain ⟨lo,hi⟩ := mem_Icc.mp (bounds n (mem_filter.mpr ⟨hn,hd⟩))
    exact Nat.dvd_factorial lo hi)
  intro n hn hd
  have hm : n ∈ A := mem_filter.mpr ⟨hn,hd⟩
  obtain ⟨lo,hi⟩ := mem_Icc.mp (bounds n hm)
  have hx : 0 < D / (n/d) :=
    Nat.div_pos (Nat.le_of_dvd Dpos (Nat.dvd_factorial lo hi)) lo
  exact thin.not_ge (Nat.le_of_dvd (hx.trans_le (single_le_sum
    (f := fun i => D / (i/d)) (fun _ _ => Nat.zero_le _) hm)) ht)
end Gap287

open Real Finset
namespace Gap287
lemma window {z m : ℕ} (hz : 0 < z) (hm : z ≤ m) :
    ∑ n ∈ Ioc z m, 1/(n:ℝ) ≤ log m - log z := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [sum_Ioc_succ_top hm]
    have ha : (0:ℝ) < m := by exact_mod_cast hz.trans_le hm
    have hb : (0:ℝ) < ↑(m+1:ℕ) := by positivity
    have h := log_le_sub_one_of_pos (div_pos ha hb)
    rw [log_div ha.ne' hb.ne'] at h
    have he : 1/(↑(m+1:ℕ):ℝ) + ((m:ℝ)/↑(m+1:ℕ)-1) = 0 := by
      push_cast
      field_simp
      ring
    linarith

end Gap287
namespace Gap287.Jump
def digits (n a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | j+1, d =>
    -- Compute y^64 * a^(d%64) mod n, reducing after each square.
    Nat.mod (Nat.mul
      (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow (Nat.mod (Nat.pow
        (Nat.mod (Nat.pow (Nat.mod (Nat.pow (digits n a j (Nat.div d 64)) 2) n)
          2) n) 2) n) 2) n) 2) n) 2)
      (Nat.pow a (Nat.mod d 64))) n
private theorem digits_spec (n a j d : ℕ) (hn : 1 < n) (hd : d < 64 ^ j) :
    digits n a j d = a^d % n := by
  induction j generalizing d with
  | zero =>
    have : d = 0 := by simpa using hd
    simp [this, digits, Nat.mod_eq_of_lt hn]
  | succ j ih =>
    rw [pow_succ] at hd
    have hi : d / 64 < 64 ^ j := by omega
    rw [digits]
    change (((((((digits n a j (d/64))^2 % n)^2 % n)^2 % n)^2 % n)^2 % n)^2 *
      a^(d%64)) % n = _
    rw [ih _ hi, Nat.mul_mod]
    simp only [← Nat.pow_mod, ← pow_mul, Nat.mul_assoc]
    rw [← Nat.mul_mod, ← pow_add]
    exact congrArg (fun e => a^e % n) (Nat.div_add_mod' d 64)
def mp (n a d : ℕ) : ℕ := digits n a (d.log2/6+1) d
private theorem mp_spec {n : ℕ} (hn : 1 < n) (a d : ℕ) : mp n a d = a^d % n := by
  apply digits_spec _ _ _ _ hn
  rw [show (64:ℕ) = 2^6 by decide, ← pow_mul]
  exact Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
private theorem mp_cast {n : ℕ} (hn : 1 < n) (a d : ℕ) :
    (mp n a d : ZMod n) = (a : ZMod n)^d := by
  rw [mp_spec hn, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff]
  exact Nat.mod_mod _ _
private theorem mp_one {n : ℕ} (hn : 1 < n) (a d : ℕ) :
    mp n a d = 1 ↔ (a : ZMod n)^d = 1 := by
  rw [← mp_cast hn, ← Nat.cast_one (R := ZMod n), ZMod.natCast_eq_natCast_iff]
  unfold Nat.ModEq
  rw [mp_spec hn, Nat.mod_mod, Nat.mod_eq_of_lt hn]
structure Pratt where
  n : ℕ
  a : ℕ
  factors : List ℕ
def Pratt.valid (r : Pratt) (known : List ℕ) : Bool :=
  decide (1 < r.n) && decide (r.factors.prod = r.n-1) &&
  decide (mp r.n r.a (r.n-1) = 1) &&
  r.factors.all fun p => decide (p ∈ known) && decide (mp r.n r.a ((r.n-1)/p) ≠ 1)
theorem Pratt.prime {r : Pratt} {known : List ℕ} (h : r.valid known = true)
    (hk : ∀ n ∈ known, Nat.Prime n) : r.n.Prime := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hn, he⟩, ha⟩, hall⟩ := h
  apply lucas_primality _ _ ((mp_one hn _ _).mp ha)
  intro p hp hd
  rw [← he] at hd
  obtain ⟨b,hb,hpb⟩ := hp.prime.dvd_prod_iff.mp hd
  obtain ⟨hbk,hshort⟩ := hall b hb
  rw [(Nat.prime_dvd_prime_iff_eq hp (hk _ hbk)).mp hpb]
  exact fun h => hshort ((mp_one hn _ _).mpr h)
def proves (p : ℕ) : List ℕ → List Pratt → Bool
  | known, [] => decide (p ∈ known)
  | known, r::rs => r.valid known && proves p (r.n :: known) rs
def seeds : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127]
theorem seeds_ok : ∀ n ∈ seeds, Nat.Prime n := by
  have h : seeds.all (fun p => decide (Nat.Prime p)) = true := by decide +kernel
  simpa only [List.all_eq_true,decide_eq_true_eq] using h
theorem proves_prime {p : ℕ} {rs : List Pratt} (h : proves p seeds rs = true) :
    p.Prime := by
  suffices aux : ∀ ks, (∀ n ∈ ks, Nat.Prime n) → proves p ks rs = true → p.Prime by
    exact aux seeds seeds_ok h
  clear h
  induction rs with
  | nil =>
    intro ks hk hk'
    exact hk _ (of_decide_eq_true hk')
  | cons r rs ih =>
    intro ks hk hc
    obtain ⟨hr,ht⟩ := Bool.and_eq_true _ _ |>.mp hc
    exact ih _ (List.forall_mem_cons.mpr ⟨Pratt.prime hr hk,hk⟩) ht
def orderTest (q p t a : ℕ) : Bool :=
  let h := mp q (a^2) (p^(t-1))
  decide (h ≠ 1) && decide (mp q h p = 1)
theorem order_prime {p t a q : ℕ} (hp : p.Prime) (hp2 : 2 < p) (ht : 0 < t)
    (he : q = 2*p^t + 1) (h : orderTest q p t a = true) : q.Prime := by
  have hpt : 0 < p^t := pow_pos hp.pos _
  have hq : 1 < q := by omega
  let _ : NeZero q := ⟨by omega⟩
  let x : ZMod q := ((a^2 : ℕ) : ZMod q)
  have hpow : p^t = p^(t-1)*p := by rw [← pow_succ, Nat.sub_add_cancel ht]
  simp only [orderTest, Bool.and_eq_true, decide_eq_true_eq] at h
  have hx : x ^ (p^t) = 1 := by
    rw [hpow, pow_mul]
    exact (congrArg (· ^ p) (mp_cast hq _ _).symm).trans ((mp_one hq _ _).mp h.2)
  have ho : orderOf x = p^t := by
    apply orderOf_eq_of_pow_and_pow_div_prime hpt hx
    intro r hr hd
    rw [(Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hd),
      hpow, Nat.mul_div_cancel _ hp.pos]
    exact fun h' => h.1 ((mp_one hq _ _).mpr h')
  let u : (ZMod q)ˣ := Units.mkOfMulEqOne x (x^(p^t-1))
    (by rw [← pow_succ', Nat.sub_add_cancel hpt, hx])
  have hd : p^t ∣ q.totient := by
    rw [← ho, show orderOf x = orderOf u from
      orderOf_injective (Units.coeHom _) Units.val_injective u, ← ZMod.card_units_eq_totient]
    exact orderOf_dvd_card
  have hc : Nat.Coprime 2 (p^t) := by
    apply Nat.Coprime.pow_right
    exact (hp.coprime_iff_not_dvd.mpr (fun h' =>
      hp2.not_ge (Nat.le_of_dvd (by decide : 0 < 2) h'))).symm
  have hdiv := hc.mul_dvd_of_dvd_of_dvd (Nat.totient_even (by omega : 2 < q)).two_dvd hd
  have hlo := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega : 0 < q)) hdiv
  exact (Nat.totient_eq_iff_prime (by omega : 0 < q)).mp
    (by have := Nat.totient_lt q hq; omega)
structure Witness where
  p : ℕ
  t : ℕ
  a : ℕ
  rows : List Pratt
def Witness.z (w : Witness) : ℕ := 2*w.p^w.t
def Witness.top (w : Witness) : ℕ := 27*w.z/10
def Witness.valid (w : Witness) : Bool :=
  decide (600 < w.p) && decide (0 < w.t) && proves w.p seeds w.rows &&
  orderTest (w.z+1) w.p w.t w.a
theorem Witness.primes {w : Witness} (h : w.valid = true) :
    600 < w.p ∧ 0 < w.t ∧ w.p.Prime ∧ (w.z+1).Prime := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hp,ht⟩,hc⟩,ho⟩ := h
  have hp' := proves_prime hc
  exact ⟨hp,ht,hp',order_prime hp' (by omega) ht rfl ho⟩
def check (hi : ℕ) : ℕ → List Witness → Bool
  | lo, [] => decide (hi < lo)
  | lo, w::ws => decide (w.z+2 ≤ lo) && w.valid && check hi (w.top+1) ws
theorem covered {lo hi M : ℕ} {ws : List Witness} (h : check hi lo ws = true)
    (hl : lo ≤ M) (hu : M ≤ hi) :
    ∃ w : Witness, w.valid = true ∧ w.z+2 ≤ M ∧ M ≤ w.top := by
  induction ws generalizing lo with
  | nil =>
    have : hi < lo := of_decide_eq_true h
    omega
  | cons w ws ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hm : M ≤ w.top
    · exact ⟨w,h.1.2,h.1.1.trans hl,hm⟩
    · exact ih h.2 (by omega)
open Finset Real
def SafeAt (M : ℕ) : Prop :=
  ∀ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ),
    StrictMono s → 1 < s ⟨0,by omega⟩ → ∑ i, 1/(s i:ℝ) = 1 →
    s ⟨k-1,by omega⟩ = M → 3 ≤ Erdos287.max_gap k s
def Range (lo hi : ℕ) : Prop := ∀ M, lo ≤ M → M ≤ hi → SafeAt M
theorem Range.join {a b c d : ℕ} (left : Range a b) (right : Range c d)
    (link : c ≤ b+1) : Range a d := by
  intro M hM hm
  by_cases h : M ≤ b
  · exact left M hM h
  · exact right M (by omega) hm
private theorem above {r z : ℕ} (s : Fin (r+1) → ℕ)
    (hg : Erdos287.max_gap (r+1) s < 3)
    (hlast : z+2 ≤ s (Fin.last r))
    (holes : ∀ i, s i ≠ z ∧ s i ≠ z+1) (i : Fin (r+1)) :
    z+2 ≤ s i := by
  induction i using Fin.reverseInduction with
  | last => exact hlast
  | cast i ih =>
    have hstep : s i.succ - s i.castSucc ≤ Erdos287.max_gap (r+1) s :=
      Finset.le_sup (f := fun j : Fin (r+1-1) =>
        s ⟨j.val+1,by omega⟩ - s ⟨j.val,by omega⟩) (mem_univ i)
    have := holes i.castSucc
    omega
private theorem short_window {z M : ℕ} (hz : 0 < z) (hl : z ≤ M) (hu : M ≤ 27*z/10) :
    ∑ n ∈ Ioc z M, 1/(n:ℝ) < 1 := by
  apply (window hz hl).trans_lt
  have hz' : (0:ℝ) < z := by exact_mod_cast hz
  have hm : (0:ℝ) < M := by exact_mod_cast hz.trans_le hl
  have hu' : 10*(M:ℝ) ≤ 27*z := by exact_mod_cast (show 10*M ≤ 27*z by omega)
  rw [← log_div hm.ne' hz'.ne', log_lt_iff_lt_exp (by positivity), div_lt_iff₀ hz']
  linarith [mul_lt_mul_of_pos_right exp_one_gt_d9 hz']
theorem interval {p t z : ℕ} (hp : p.Prime) (hb : 600 < p)
    (ht : 0 < t) (he : z = 2*p^t) (hq : (z+1).Prime) :
    Range (z+2) (27*z/10) := by
  intro M hl hu k hk s hm hfirst hs hlast
  cases k with
  | zero => omega
  | succ r =>
    change s (Fin.last r) = M at hlast
    change 1 < s 0 at hfirst
    by_contra! hg
    let A := univ.image s
    have hA : mass A = 1 := by
      unfold mass A
      rw [sum_image hm.injective.injOn, hs]
    have hmem (i) : s i ∈ A := mem_image_of_mem _ (mem_univ i)
    have hpos : ∀ n ∈ A, 0 < n := by
      intro n hn
      obtain ⟨i,_,rfl⟩ := mem_image.mp hn
      exact (Nat.zero_lt_one.trans hfirst).trans_le (hm.monotone (Fin.zero_le i))
    have hmax : ∀ n ∈ A, n ≤ M := by
      intro n hn
      obtain ⟨i,_,rfl⟩ := mem_image.mp hn
      exact (hm.monotone (Fin.le_last i)).trans hlast.le
    have hz0 : 0 < z := by rw [he]; exact Nat.mul_pos (by decide) (pow_pos hp.pos _)
    have h1 : ∀ n ∈ A, n < p^t * (5+1) := by
      intro n hn
      have := hmax n hn
      omega
    have h2 : ∀ n ∈ A, n < (z+1)^1 * (2+1) := by
      intro n hn
      rw [pow_one]
      have := hmax n hn
      omega
    have hsmall : 2 * Nat.factorial 2 < z+1 := by
      have : p ≤ p^t := Nat.le_of_dvd (pow_pos hp.pos _) (dvd_pow_self p ht.ne')
      rw [show 2 * Nat.factorial 2 = 4 by decide]
      omega
    have holes (i) : s i ≠ z ∧ s i ≠ z+1 := by
      constructor
      · intro hi
        exact absent hA hpos hp ht h1 hb _ (hmem i)
          (by rw [hi, he]; exact dvd_mul_left ..)
      · intro hi
        exact absent hA hpos hq (by decide : 0 < 1) h2 hsmall _ (hmem i)
          (by rw [hi, pow_one])
    have hsub : A ⊆ Ioc z M := by
      intro n hn
      refine mem_Ioc.mpr ⟨?_,hmax n hn⟩
      obtain ⟨i,_,rfl⟩ := mem_image.mp hn
      have := above s hg (hl.trans hlast.ge) holes i
      omega
    have hlt : mass A < 1 :=
      (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)).trans_lt
        (short_window hz0 (by omega) hu)
    exact hlt.ne hA
theorem check_sound {lo hi : ℕ} (ws : List Witness) (h : check hi lo ws = true) :
    Range lo hi := by
  intro M hl hu
  obtain ⟨w,hw,hlo,hhi⟩ := covered h hl hu
  obtain ⟨hb,ht,hp,hq⟩ := Witness.primes hw
  exact interval hp hb ht rfl hq M hlo hhi

/-
A compact postfix description of a Pratt tree. Each odd byte is a proposed
small prime. An even two-byte word contains a Lucas base, a multiplicity of
2 and a stack arity. The product of those factors plus one gives the next
candidate. The low byte of a whole record is t and the next byte is the
instruction count. No correctness of the encoding is needed: the decoded
Witness is subjected to all of the prime, order and interval checks above.
-/
def readTree : ℕ → ℕ → List ℕ → List Pratt → List Pratt
  | 0, _, _, rs => rs
  | k+1, v, stack, rs =>
    if Nat.mod v 2 = 1 then
      readTree k (Nat.div v 256) (Nat.mod v 256 :: stack) rs
    else
      let a := Nat.mod (Nat.div v 2) 64
      let m := Nat.mod (Nat.div v 128) 32
      let r := Nat.mod (Nat.div v 4096) 16
      let fs := List.replicate m 2 ++ stack.take r
      let p := Nat.add fs.prod 1
      readTree k (Nat.div v 65536) (p :: stack.drop r) (⟨p,a,fs⟩ :: rs)

def unpackRow (v : ℕ) : Witness :=
  let rs := readTree (Nat.mod (Nat.div v 256) 256) (Nat.div v 65536) [] []
  ⟨(rs.headD ⟨0,0,[]⟩).n, Nat.mod v 256, 2, rs.reverse⟩

def runBlock (lo hi : ℕ) (rows : List ℕ) : Bool :=
  check hi lo (rows.map unpackRow)

theorem startBlock {lo hi : ℕ} (rows : List ℕ)
    (hc : runBlock lo hi rows = true) : Range lo hi :=
  check_sound _ hc

theorem addBlock {lo m hi : ℕ} (prev : Range lo m) (rows : List ℕ)
    (hc : runBlock (m+1) hi rows = true) : Range lo hi :=
  prev.join (check_sound _ hc) (le_refl _)

def saved : ℕ := 2454985271
def site : ℕ := 6*saved^224
def finalEndpoint : ℕ := 2718*site/1000
private def baseProof : List Pratt :=
  [⟨5,2,[2,2]⟩, ⟨11,2,[2,5]⟩, ⟨23,5,[2,11]⟩, ⟨3,2,[2]⟩, ⟨7,3,[2,3]⟩,
   ⟨491,2,[2,5,7,7]⟩, ⟨181,2,[2,2,3,3,5]⟩, ⟨1811,6,[2,5,181]⟩, ⟨3623,5,[2,1811]⟩,
   ⟨21739,2,[2,3,3623]⟩, ⟨saved,7,[2,5,23,491,21739]⟩]
theorem saved_prime : saved.Prime := proves_prime (rs := baseProof) (by decide +kernel)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem plus_prime : (site+1).Prime :=
  proves_prime (rs := baseProof ++ [⟨site+1,5,2::3::List.replicate 224 saved⟩])
    (by decide +kernel)
open Finset Real
theorem absent_common {s : Finset ℕ} (hs : mass s = 1) (hpos : ∀ n ∈ s, 0 < n)
    {p e K D : ℕ} (hp : p.Prime) (he : 0 < e)
    (hK : ∀ n ∈ s, n < p^e * (K+1))
    (Dpos : 0 < D) (clears : ∀ j ∈ Icc 1 K, j ∣ D) (hsmall : K * D < p) :
    ∀ n ∈ s, ¬p^e ∣ n := by
  let d := p^e
  let A := s.filter (fun n => d ∣ n)
  have dpos : 0 < d := pow_pos hp.pos _
  have bounds (n : ℕ) (hn : n ∈ A) : n/d ∈ Icc 1 K := by
    obtain ⟨hn',hd⟩ := mem_filter.mp hn
    exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le dpos).2 (by
      rw [one_mul]; exact Nat.le_of_dvd (hpos _ hn') hd),
      Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul dpos).mpr (by
        rw [Nat.mul_comm]; exact hK _ hn'))⟩
  have inj : Set.InjOn (fun n => n/d) ↑A := by
    intro a ha b hb hab
    change a/d = b/d at hab
    rw [← Nat.div_mul_cancel (show d ∣ a from (mem_filter.mp ha).2),
        ← Nat.div_mul_cancel (show d ∣ b from (mem_filter.mp hb).2), hab]
  have ca : A.card ≤ K := by
    simpa using card_le_card_of_injOn (fun n => n/d) (fun n => bounds n) inj
  let T := ∑ n ∈ A, D / (n / d)
  have thin : T < p := calc
    T ≤ A.card * D := by
      simpa using sum_le_card_nsmul A (fun n => D / (n / d)) D (fun _ _ => Nat.div_le_self ..)
    _ ≤ K * D := Nat.mul_le_mul_right _ ca
    _ < p := hsmall
  have ht : p ∣ T := row_dvd hs hpos hp he (fun n hn hd => by
    obtain ⟨lo,hi⟩ := mem_Icc.mp (bounds n (mem_filter.mpr ⟨hn,hd⟩))
    exact clears _ (mem_Icc.mpr ⟨lo,hi⟩))
  intro n hn hd
  have hm : n ∈ A := mem_filter.mpr ⟨hn,hd⟩
  obtain ⟨lo,hi⟩ := mem_Icc.mp (bounds n hm)
  have hx : 0 < D / (n/d) :=
    Nat.div_pos (Nat.le_of_dvd Dpos (clears _ (mem_Icc.mpr ⟨lo,hi⟩))) lo
  exact thin.not_ge (Nat.le_of_dvd (hx.trans_le (single_le_sum
    (f := fun i => D / (i/d)) (fun _ _ => Nat.zero_le _) hm)) ht)
private theorem short_saved_window {z M : ℕ} (hz : 0 < z) (hl : z ≤ M) (hu : M ≤ 2718*z/1000) :
    ∑ n ∈ Ioc z M, 1/(n:ℝ) < 1 := by
  apply (window hz hl).trans_lt
  have hz' : (0:ℝ) < z := by exact_mod_cast hz
  have hm : (0:ℝ) < M := by exact_mod_cast hz.trans_le hl
  have hu' : 1000*(M:ℝ) ≤ 2718*z := by exact_mod_cast (show 1000*M ≤ 2718*z by omega)
  rw [← log_div hm.ne' hz'.ne', log_lt_iff_lt_exp (by positivity), div_lt_iff₀ hz']
  linarith [mul_lt_mul_of_pos_right exp_one_gt_d9 hz']
theorem six_interval {p t z : ℕ} (hp : p.Prime) (hb : 16*720720 < p)
    (ht : 0 < t) (he : z = 6*p^t) (hq : (z+1).Prime) :
    Range (z+2) (2718*z/1000) := by
  intro M hl hu k hk s hm hfirst hs hlast
  cases k with
  | zero => omega
  | succ r =>
    change s (Fin.last r) = M at hlast
    change 1 < s 0 at hfirst
    by_contra! hg
    let A := univ.image s
    have hA : mass A = 1 := by
      unfold mass A
      rw [sum_image hm.injective.injOn, hs]
    have hmem (i) : s i ∈ A := mem_image_of_mem _ (mem_univ i)
    have hpos : ∀ n ∈ A, 0 < n := by
      intro n hn
      obtain ⟨i,_,rfl⟩ := mem_image.mp hn
      exact (Nat.zero_lt_one.trans hfirst).trans_le (hm.monotone (Fin.zero_le i))
    have hmax : ∀ n ∈ A, n ≤ M := by
      intro n hn
      obtain ⟨i,_,rfl⟩ := mem_image.mp hn
      exact (hm.monotone (Fin.le_last i)).trans hlast.le
    have hz0 : 0 < z := by rw [he]; exact Nat.mul_pos (by decide) (pow_pos hp.pos _)
    have h1 : ∀ n ∈ A, n < p^t * (16+1) := by
      intro n hn
      have := hmax n hn
      omega
    have h2 : ∀ n ∈ A, n < (z+1)^1 * (2+1) := by
      intro n hn
      rw [pow_one]
      have := hmax n hn
      omega
    have hsmall : 2 * Nat.factorial 2 < z+1 := by
      have : p ≤ p^t := Nat.le_of_dvd (pow_pos hp.pos _) (dvd_pow_self p ht.ne')
      rw [show 2 * Nat.factorial 2 = 4 by decide]
      omega
    have holes (i) : s i ≠ z ∧ s i ≠ z+1 := by
      constructor
      · intro hi
        exact absent_common hA hpos hp ht h1 (D := 720720) (by decide)
          (by decide +kernel) hb _ (hmem i)
          (by rw [hi, he]; exact dvd_mul_left ..)
      · intro hi
        exact absent hA hpos hq (by decide : 0 < 1) h2 hsmall _ (hmem i)
          (by rw [hi, pow_one])
    have hsub : A ⊆ Ioc z M := by
      intro n hn
      refine mem_Ioc.mpr ⟨?_,hmax n hn⟩
      obtain ⟨i,_,rfl⟩ := mem_image.mp hn
      have := above s hg (hl.trans hlast.ge) holes i
      omega
    have hlt : mass A < 1 :=
      (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)).trans_lt
        (short_saved_window hz0 (by omega) hu)
    exact hlt.ne hA
theorem saved_interval : Range (site+2) finalEndpoint :=
  six_interval saved_prime (by decide +kernel) (by decide : 0 < (224:ℕ)) rfl plus_prime


/- Carry each checked interval forward in order. Short definitions keep
   the number of simultaneous certificate evaluations small. -/
private structure Certified (lo hi : ℕ) : Type where
  bound : Range lo hi
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w0 : Certified 382613444 (27*(2*18269^3)/10) :=
  ⟨startBlock [85912009970727916422259745972534315521,257143652334303308350520598123710977,1439619348113054004376765076000320333512248577,22123698086174768443150888451478160870145,37959005700867,1311617485317976006898298193411,4648814723662595,80358778619096314611203,13666959720121347,13798892590793731,78105859113415711327491,20571228351789444533257731] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w1 : Certified 382613444 (27*(2*830597^3)/10) :=
  ⟨addBlock w0.bound [600242893636346512643,2358231515009582083,80358702057902785365507,153552801154062468843011,13939630382973955,153552080419801040356867,19966774548822942359684611,662190569056643231712576579111171,4648846235416200451,14643317421835267,153551648505245370746371,39913686008574807674390275] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w2 : Certified 382613444 (27*(2*44076881^3)/10) :=
  ⟨addBlock w1.bound [59256939836365962184427267,59256347150724822291252739,229441839344149359822339,334987046194446884644987224393731,994157201761529509223525232478467,1308543754426260760237342787331,21985169392230184426307462102974138627,58651921651334926764410627,171430893571531017084607450971834883,19978731910504250382471202819,334984674723333463472001427574557187,160671515250348961891843] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w3 : Certified 382613444 (27*(2*2342311319^3)/10) :=
  ⟨addBlock w2.bound [24930501549714313202619189251,252070188587315647670951673451842051,171428274182500948875004356707158275,21954025465117351482867713988157180419,3122617089497921777466139918500996573461134171930169091,11234886968705460632485422156897174883075,21953566583957861483320156202317967198979,5660104917918972403117443615410548443907,86420980082868308438265712225835748099,43272708628572187470545427183789345539,425890434554409346834100122448235011,47762153062817004539836940449253696396093007269123] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w4 : Certified 382613444 (27*(2*4538519^5)/10) :=
  ⟨addBlock w3.bound [6179376563093523205806576558041565926183709476745318147,368316535462603367032903209122699616211504131,2832517240141562977999751183211659407723267,11064665264082717656306327383586835728899,21977481869485279204253482501934343064323,2832575575333885418353148270696087153478659,25073401211068225571669870595,1683919405162260633865978763741443,11234755106501637914580594809878186625797,16522330173585672335038779590731525982725,58755783449313365113636613,2583003023873619402473261828101] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w5 : Certified 382613444 (27*(2*49204049^5)/10) :=
  ⟨addBlock w4.bound [41131908953427788383454981,78599197809660439399565061,11077853952197731401687607459630820690437,4757495602868192517,1310418268473090691316666402821,19966642689634221484652955653,16522340802756710980467944505378788412165,4758623829740684549,2695642470389847393215724324869,23958241878514457778816122314072459781,5111462919722784143375532886021,6133312598174475121982071871054059473669] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w6 : Certified 382613444 (27*(2*533643839^5)/10) :=
  ⟨addBlock w5.bound [20433316390199584878661863173,11234720902677574619979695302100347193861,1309326793494319203086843674953989,65153046276364579949486849272316496389,5633354448953482738163014722713483938309,188486339942662867831622488672278553119980588549,1083861632269711786977999176748124593661742085,5628286683915150677095607143486927473413,85756076892745798530395073372474247941,169039875831297044505040654367131909,994156553049035681780346344900869,27422010164146185276646566918691898985477] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w7 : Certified 382613444 (27*(2*5787887543^5)/10) :=
  ⟨addBlock w6.bound [984020936014209710190539603642629,64488796094196984991147176064634259973,379477626546377316007423305237170618315901957,7058143537425666181596620137758897086598149,67157393377221980256201182214486166021,11064521117072486148249913205212201552645,17022120030956674615058500395359076027141,43252222080819057601170310238252501765,279830188738454764124667284816845182857151712517,7057462962143703812641596537605163965418501,425971723272805992082946110543825413,368849938306956460769520138269882971934887173] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w8 : Certified 382613444 (27*(2*51591587^7)/10) :=
  ⟨addBlock w7.bound [1633528434560763583160078698744325,1796953942317246662998233462200664128576228613,3210915081208857740971404003444958357349601604243623685,5151089401916682731992635345157,43335988392848251233266899583958321669,78476451610578556617541238401539659256416732942680719378288901,420657576619520977885211053857245701,48253115118722858883566919350451245619585126436101,176822453283369455587390987073947911,1318675090391645456896565501561351,679947601550814753152457824209159,21954045717256163678184591788437998087] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w9 : Certified 382613444 (27*(2*283135889^7)/10) :=
  ⟨addBlock w8.bound [179257284274927825827676608464881927,15014940087474321513503196935,24622531213421465696715466540139088391,11077875694451348305065668084495966472967,64488675628392263820043422290015226375,42341314383882535290996487,6393966371354072851633614817543,11064745744680157532866958332471328246279,22123707497132358453828438739248610610183,1348252725881798310108788099335,4233815974937265042683916092446243361458951,3963273607485712764747182311431] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w10 : Certified 382613444 (27*(2*1553991149^7)/10) :=
  ⟨addBlock w9.bound [5622832513835024373203657174148351636212999,2832535929490215751623765326709178995903239,1664268349841726212777655912434183,94424189787900035007993570180249817700610411783,98783023619008636587784787253332487,1438779675506982993130395480185829573069575,254504074053167981125344982690236935,5620230471207148561618261788064869976839,277377106085417688523386726592328625934502923783,11234754788344649564170467961376409455367,368844483187333596652033659656380228142566407,279831237488054468898905083844559920266319695367] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w11 : Certified 382613444 (27*(2*8529572021^7)/10) :=
  ⟨addBlock w10.bound [88425083856697672702524183126593702407,1024738646346380020997036745492743,334996792524139708003794827413767,22123698775735223985402948420689032580103,11064592693630902036839760012676505209607,726692476410614751214822934723209609165737223,16532995586336879812972921799305339800327,3122750437182949054354301941917953951833144914562191111,16522342384870077930960410115954620435207,379483241206166026300795141905375720389676295,85870962957450207761351993265769220871,22123697600668302375708476247060647709447] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w12 : Certified 382613444 (27*(2*6160079^11)/10) :=
  ⟨addBlock w11.bound [11407462279239904020740996071800285235975,368327767289047574745081408632698308135291911,4314121853112748564982822673112535866870535,107065263670322778158274962220095703815,251910015268479607136979398123915527,11104470040788829914975177011511514172167,431407250592733140099891681143622407,8451259537216821419419256539921200831990791,5620110380496692244480735343478118663130375,335462103209023985306746760530189,15027028573250777296904325131,335779027985223952282381927385099] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w13 : Certified 382613444 (27*(2*18168299^11)/10) :=
  ⟨addBlock w12.bound [39309296882929047085582091,41756257448277778735499019,669647919834408897120040279935243,4942143168995722507,64581891050121643733350772729534941451,669649776744465554822148862576651,25230305560221463478751660043,23293303996480449707487099770412009739,24930491993562294391513483275,43221339339549937174581037358598261259,168831337249503940475033330932844811,168832609851648507512299476915390987] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w14 : Certified 382613444 (27*(2*53636201^11)/10) :=
  ⟨addBlock w13.bound [368333046743284216733294001008656467710249995,2656059006134348951644972058635,710361311179827626611725429311755,423699934317158528987357880460315147,25230305560219774646075197451,5732879978204465857750566667,1308533917141074988808649345272075,11072848904749610634824331987616660785931,65828166564288639292171609986640448267,2579254345736540843725880100875,42340871661461782722447115,6458958223787219155368217610507] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w15 : Certified 382613444 (27*(2*158450819^11)/10) :=
  ⟨addBlock w14.bound [5193164590025393553979194148875,168831817724813132499640740542614027,22144964514549475781709720634588107966987,15346137781274511550821893899,43376555747975601983685702421796162059,16509111020785755369071013807604604733963,59256609956841194180773643,5707903167993284599780985193451053525043979,4002885239767884042985419245579,168832125746211929358323038377150987,245674685899161497568779,5111482450990139588547610872075] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w16 : Certified 382613444 (27*(2*468218477^11)/10) :=
  ⟨addBlock w15.bound [11234809165414442925931153647101106522891,262335949185584544600075600673835531,21982798902888826228120107875467589913611,2834637914025793678098113609881024975014923,22618975674495428255113483641106401803,369192932444064168235748976317949816004873227,279830202824277720240833035268445740858380979467,11088540713238966915130647866047486429963,20278545514201026181754325003,736279173930154137512350997375604099013348107,3963292919175505377301062551563,2615780761869574335175995623435] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w17 : Certified 382613444 (27*(2*1383589841^11)/10) :=
  ⟨addBlock w16.bound [1104411269189185010643910733148943735063645195,107148339783138580688633473010235280139,11747976844653973523776314371325600926475,11577633648644533504301142087710452026123,29870172448352896241612425227,5623513068517463148843623550828287186766859,191386138863449013368518492965842371350369078283,43885648471154614075466105099558127883,3923671598451570392740370515723,335187501294061239951049907137350155,169197708241789339721943478628190731,342813690424847694822371876947298827] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w18 : Certified 382613444 (27*(2*4088616167^11)/10) :=
  ⟨addBlock w17.bound [194242368791783853928725927615276644399233568267,277198720502851704272395292569600056104839351819,5620110387037853537906591546845190835866379,340217538895722098885258117910563339,85807999861166742374568940310848670219,368542561954972968485441536428615427200280497675,70962917103985047369037874080652674670886138744331,11234828444049597681788431142804852247563,5620112935018566008222852981132087304588299,21961572781229223834794259558576969681675,11077885440149817955871966418856268990987,21985168922467574495455727357683763723] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w19 : Certified 382613444 (27*(2*339657611^13)/10) :=
  ⟨addBlock w18.bound [17022287148472149075247631373269964360459,47523089074249539165616560903464649413871377255947,1004456227071248614102202654066955,11407472000060729588738598877944576412427,16509547204305812021943100681105443195403,3094571065521497503416028511598108723579659,47625319567757252229470831684051239690421198851595,2832535708883990281379256463860837579688971,64602664040491256921214461311693294349,1082807425271585697687473468657074212038577677,1339115973320854361811448515332621,276975715151768401846149707761343644718277659917] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w20 : Certified 382613444 (27*(2*849562949^13)/10) :=
  ⟨addBlock w19.bound [174068333801502615585143208226261517,11064656756479528826787428739509490486285,80450365760865116389443341,43885395808560378246176567790824786445,5620110306810707285440303186872480052874253,22123696867891981536256082959549574614029,1035197351258187724765759808407821,1318834175404733122423494528796941,1328977258876457807865196738971917,27568214737402218410813165654432929352717,337580825627292136952987084322572813,5151084499358902798157328615437] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w21 : Certified 382613444 (27*(2*2125022099^13)/10) :=
  ⟨addBlock w20.bound [4743419208218469996348983677105579697377339185488400141,85808163383142723517598310698781968909,1349577802174984448080528029977101,43252101616239836951296632961572080141,340217540131416962454931174686657037,4226313712116568275887764067727001686051853,21953597831268762743657361193759214996237,797283448284762032111007366159106673048387268676034039821,5669113637392288364854599518122944925862925,3118127082436499725623434770685901013918638854894980877,2876073382792758731108096255241886225337101,5620233108875261650841454073888978701069] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w22 : Certified 382613444 (27*(2*5315445983^13)/10) :=
  ⟨addBlock w21.bound [379504851793902926125480888311488367796751629,4269869813209572241006669604406258804133133,1440820144206065290091378628265801661877261,1311232058451217850074764013406477,418548206625129432324455125127334669,107688338659483184221256559759853292301,5622832545625598427524058933463921573039373,1818035806904438765080409554276955833580064013,2152372757457596916261776654742994468273851661,1189601562273404800024670336770698325577433045585134686221,252273028804996408893904322826668557,1082459662170343989874433972078411956120522253] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w23 : Certified 382613444 (27*(2*13295908823^13)/10) :=
  ⟨addBlock w22.bound [85756077680426946188191636493221563149,7021393062689914742868018999315706820758541,7027518145253093845729459199789569101859853,22123696866187037003196375410670361185037,21953555643593269058744561289878823046157,5622832753054118351986527974461266026892301,1438748246601902352684071309359224096438422541,335187689482120822506238174015850765,185769479412597901525317113161198202982893161485,12352675363286565883671525464906187084382146762182157,4269906371252161170818156170338539842636813,1439271579780894552507113555453798179580349709] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w24 : Certified 382613444 (27*(2*33258235121^13)/10) :=
  ⟨addBlock w23.bound [736284105288063162863823824620835517813951245,2876203727647669204024092911111709109587213,254504075350343573357991111822346765,97149149142929908773239943685683523662322535949,7016629088539133093518133651008065123585037,368453546201970103788177817527911671300741336589,16679179857365911146082248259909288266509,376927634664890628462159771686413752029277916429,6183118384209817944268137333392822108903956282100879373,64644198187952690738508457378745355021,47693024630179987537617443722801658940859373129229,376927634672085132142865210933543332607171038477] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w25 : Certified 382613444 (27*(2*224136149^17)/10) :=
  ⟨addBlock w24.bound [64613085594921278177586461359249361425,6418725172139491943073057278225,3845669709867753365354101671953,257140820107109300933933614712162833,88355288310577947116488761537399313,25075572536650139779968337937,85849538557587518864847982014180559633,171427332486031461495419076151937297,1482334478700673430283699151551625788984337,3884043076270962873469266364433,11064665426342491849393101340489938831889,1482335143309698828307243631889098833071121] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w26 : Certified 382613444 (27*(2*451791293^17)/10) :=
  ⟨addBlock w25.bound [64581891047114651990007162908179106321,3845749137175786044470325872657,1339116597220120578639769159141649,16509174302061543886196407234046179478289,257140790362164941716673573914216721,5790454730303230890519368526894101236497,2876073307537593167260745097033220100524817,725139190426066302255824436364665331248467217,12165634053332168478547276808567062145521323298065937,5191314933512603404967845496849,5963254369914272713643428510475843996433,1093103063335947049718233894687924676085484561] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w27 : Certified 382613444 (27*(2*910747793^17)/10) :=
  ⟨addBlock w26.bound [64520361405146747256685620833263749649,2578038400451190222938177866001,24930492067803570740454819857,168831818036705652543144656458287377,1081940420633094006531203782195835125265009681,94289033055144204434252783336741528910831094801,20121395640581179361493714705,48994809726237219615864152737563563176455526223121,10375035639827838053569136401,86420690885522206588311395868872215313,78599315000641093007771409,11577749907485715964002534665332222528017] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w28 : Certified 382613444 (27*(2*1836001763^17)/10) :=
  ⟨addBlock w27.bound [94424195854842077879747555883817527175187074321,16509287893538072823241678518279170362385,4226313818092083590748563049199478126087185,1308533885730309461337219137472785,1311864091908205992041720716134673,188486867717718901695813998839336778243193506833,191474814023754352939040772449039971314771102993,7726608852016019277044040796433,1440838955989654350702921826768573897797078033,1081936359197680711776255707917586359160737041,185854868002187585147171890548110184936635174161,16509048723366635704250051623954428791569] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w29 : Certified 382613444 (27*(2*3701278781^17)/10) :=
  ⟨addBlock w28.bound [4402582604520582896366415211569601273727761,32855883703830751832342971744206743210769,2832517405970539106558417080575929216994321,659972800054679580688324943218961,11407769644341783559567309852095183522577,368319544984391593116560895991784436654555598097,44560520117877011929085639579577682449,107688339770554113712887007766569617937,1311231379006877402415817914910993,984047532865323982751612429076753,86420690899017940178977288511903697425,16679179837241955299377172258567997426705] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w30 : Certified 382613444 (27*(2*681673427^19)/10) :=
  ⟨addBlock w29.bound [16517024016311832541222376897069668568081,5270545511402661631487465883409,3114425678190146532846427320330119728492521480144752401,3114449085046961934614662956537448710249036036145483537,186124895500268667851090214302498222390542404881,65828046318089090279847179634911415057,12174586283683492110983360298729752736661275528204049,16852010235334312391795552934654497196819,1449899294617698575728835420884599636786220307,669798967862011560974610525260051,6460815161957391203579954399251,2832520062034316156328964158628700617378835] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w31 : Certified 382613444 (27*(2*1276378451^19)/10) :=
  ⟨addBlock w30.bound [23293303688044131387381103379387189779,265051563778505012385263534767671571,4745655320129857676235389683789919596477121780245925139,47579465359478273179940566672083203789544347340307,168955287696754871462042519714728211,1439619364386287467161539140262221649898310675,11415447033870236413536025422952041351699,335467062307887188817006394804243,11077822818382362481364545108712430570003,86420860597222126880784119781380917779,22466637648054248334262742412225636535059,459841803295176432760575811077713282892806819091] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w32 : Certified 382613444 (27*(2*2390038571^19)/10) :=
  ⟨addBlock w31.bound [185767766605291525637837718985898411254416739859,64540355209305172502961641692631075603,6366584173539361547319475951934500270345851160956691,334992152695064832199708238612755,23958252495032550868972775164401093139,252110908176232007602344238672448019,5623513235623602011728790328885557972241683,21954035581543990823594926376842103315,43885560568420435174704240535171304211,3923773210202061497974392686611,171429584450242965218641053012789779,1438748280390713441154505275896816402689887507] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w33 : Certified 382613444 (27*(2*4475477327^19)/10) :=
  ⟨addBlock w32.bound [65154391104183470160191905446278007315,4269870038212246106043284117253244198915091,4357662808518950046598968264387896714267411,1083515267479854419018939200759203042859355411,85756077204438944376807371502867647251,1082465188687562892239171789723531194620120339,5663666397863304656079151126051228996274963,1081938377630395998628577109405836948481314067,1482315287968905055032787206349701643569939,335187499438339996612964033824885011,1449899307660750987256846620123613500757839123,368849949003574855694435618167492260568042771] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w34 : Certified 382613444 (27*(2*8380545161^19)/10) :=
  ⟨addBlock w33.bound [379488523557284155129289505211980678800149779,26342365352232031611306238792823177179450015681811,16530305464154450748656560510742866365459,376927641984817060200330674671278909274308283411,5663682563937488498004577391435071177427987,71636663172307365880924470117766334918107102252563,4226313814765926837276166647840040597261075,2876132497062379248621674893976368663432211,334985312300034062665172307346393619,24138189744698579671235565841602449013465840094350867,118404580528605266674421029908389192127763175378707,22296496629028572368461251636448312495123] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w35 : Certified 382613444 (27*(2*15693173039^19)/10) :=
  ⟨addBlock w34.bound [65828047258594693055958448260177398547,78777800004251732530925671243650045691423814118152416014831635,107023887873462817373656986781572598547,3116647880664499542323900035474467169245028591102660371,340218032834440012134726434889992723,5620110254696953415118191083902799698070291,85808041218267575486941721184255544083,5620230471207148599431781434698738895635,1438748278506092069069251451668743553127877907,32853225247841128581328621366735148878867,1081947224951165406240043868297659976605830163,1083516607881796163837996094623232079828945939] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w36 : Certified 382613444 (27*(2*444138341^23)/10) :=
  ⟨addBlock w35.bound [85849538076218045163213592936266533655,277823121691853732574585330670969131942145756439,27568214696356639075681973413110350285847,4269872907179459636752161423462618731187223,43272954468608689259412476008285539095,150223634520874384680665748619289234199,11072558782626674633102311280353863731991,345138783089631122363636666665239,659510394393625887767205557766423,3963271104632627511849478719511,5620110244274247856934790651517524432325655,669637997567756500652827894941975] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w37 : Certified 382613444 (27*(2*745623881^23)/10) :=
  ⟨addBlock w36.bound [1014601866135172839636854880536855,1653968681433277921306028265507351,276978484140394136013315426553700717210384928023,199956889831315505440217394006081179524677832215,64540352245521051504322282051267398423,43314485517665764309953200297482455575,353198278565546290547563296694143511,3845741749074818116420436953111,1643193658744886311154215210387735,15643524257322760785067444247,5151074581285908522965716764951,1004456212352130530412983428384791] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w38 : Certified 382613444 (27*(2*1251833669^23)/10) :=
  ⟨addBlock w37.bound [1083852806205921433028321002393902094882245655,334984678421121179761768986906659095,107688338816133298517562883410115758615,2695653829735897772295997949975,27408707377115739627515586248668303264791,4226316556257941162611895020868550535219991,5633437530827179512623868755563041851927,376927636714413494144262461370941698551668345623,1093260907389893736057339413669278367384538135,4226316421846491375465312472279192294460439,1081955434294418816874708096042892399120551191,1482336503692601377259016877338598546672407] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w39 : Certified 382613444 (27*(2*2101799927^23)/10) :=
  ⟨addBlock w38.bound [23957917201510913106274987203516369431,4236522141576158208575545958985523179490583,4270553097805432878103704460194678468578071,3125610062163481004721677702760292686880081023286317079,70906424123350696376876103584667042068312946839063,1082463071773459395155635990301155119574354967,4314106748508275618109533233914453753138199,4314114537815643862554789485220123843562775,1126712072151994299915702866847127814809259287,282864155130709663672666821109921548928465702423,45225253016851174355448447433727216151,368855372201142744682466100972906212682566935] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w40 : Certified 382613444 (27*(2*3528910499^23)/10) :=
  ⟨addBlock w39.bound [100045413543112874528776805912675942703014022423,27568225365411317803354280597687359703831,1588664726460508167539565711992469196506659946807627543,276976230109923097788533494283783022006617967895,2876073468504320240239712974573265469115415,1570148638547588876801665213159557908859927,1081951100299809962596954204012114071811853591,5663669056329571147589296758283951895284503,11077954948221945690775884971648940575511,420657572895932146692811887035353623,4228358084309692581530495545261710178585623,2832567747888371483592779155282965695761175] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w41 : Certified 382613444 (27*(2*5925043001^23)/10) :=
  ⟨addBlock w40.bound [3114526039544151582149933843614215320435116704803393303,3116647881377949102976190276591651647873146022925242135,4646881035551413903567574920457883459831492531693359127,280231602151394215607158513363976517097569455383,24137992462284398738175507201502332369776634170903,1629820748572717179830209955842668835523975104760188695,11064584826459130775992231421725024389911,21966848051107891680040385023363093957399,171427338530530791182255577979619863,11072554961651390662393306645241082087959,6379111090774561897304075733271,22296496464613600510937613585272614751255] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w42 : Certified 382613444 (27*(2*9948231509^23)/10) :=
  ⟨addBlock w41.bound [45890503808897694019984217461426948887,24870159879844836994567290311205013706223309491735,4446138768255645656877894998205306245549079,679937716126571930707528377108759,11407462600906246227725991990238709484567,88355327305689406001238451826788887,97146273076500561497666111668057712116357336343,2835956466829428996728900232854976571050775,5631679844998421377671287742801260981980183,368322152506027449590448302763432035616099351,1629821342306364190432643863608027191318310097702161943,16679251935266291149250828625717705640727] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w43 : Certified 382613444 (27*(2*16703301047^23)/10) :=
  ⟨addBlock w42.bound [1081936357328494727529103032294722758193646871,809570896874351865570650101247665780299545468727372222743,73109719150152143756669806371586003540247258271255,3923688513975238996777456437271,204545735903789290768483211637179825355138214610469476569367,371174042410864231372348995619632110631754730775,12165816783066808397390153712287928458962274168934167,4357681334475477917521256251139235326397207,18338963590796082664599251441720423350065787933888279,22123760723288633093352485460841238694679,994162141930516197083206948686103,11073035825226741126722337090505200175895] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w44 : Certified 382613444 (27*(2*193191113^29)/10) :=
  ⟨addBlock w43.bound [1093107784775156465941305318643172012468407063,64488471575660205187379991049157675805,690078901576213570249667090909469,6382213232872868997539463235869,11064552260712350728336362905168041151005,22618629130524504841516676891720747549,171427812966224695054714462989912349,994159047666022123902652436777245,254544640168918079589032748153113117,59257013912001442845755165,335146934611477496423215441641933341,11407609007660831197752154026772103760413] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w45 : Certified 382613444 (27*(2*291299399^29)/10) :=
  ⟨addBlock w44.bound [64488429276645276823640592675035089437,64529967171326054281511144631604415005,64542218653959150252522824416406866717,690080739748147176332333290031389,185766356480688218153223370684140147340950572317,160673389033657975768605,87760344836929171834326617565941926429,5633520357372723164000949804969315339037,1014598067765767561232132588898589,16509038543854574687129511021481884191517,85756240894174803463041036279381035805,11109756397639400207855515464872484997917] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w46 : Certified 382613444 (27*(2*439204769^29)/10) :=
  ⟨addBlock w45.bound [1507253143091640660400142747677,58756001207221896916436765,2834598026801657413689778223961725801007901,15791022467583520138679093277,85756643652776679271326443551787293,64540356994258863731741662548274645533,6133395553216916471568065132805126163229,24195074170378821731218424217891324485710106922013,12352800369851266361429246267945689886175506595122461,7017309642846869518522630525128842284305437,45889784695445935812061319369594177821,1024746049596866679745187745302557] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w47 : Certified 382613444 (27*(2*662417153^29)/10) :=
  ⟨addBlock w46.bound [168832284756222179365399192252123677,179261249942174906972328751069858077,21961562288464433066300128167981545622557,257141453951742078034355537417669149,1082633200611372000996387378140016023667412253,4229767146462104188935051095999900367391517,22126355405002664893302961636929889438749,726697220560375428321813673964341265091071261,43315217937763527733890617128173242909,7652332421214882916339204557085,43885681029889996301158110817782794781,94562660654927875343901] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w48 : Certified 382613444 (27*(2*999011381^29)/10) :=
  ⟨addBlock w47.bound [85756076892895705368920775537524280093,64488433243466934080890712569787648541,984015375578843150910905373100061,725659400505752049592611259589894733967723805,335187687005012929235267453596666397,254504236246998706162650295124167197,1024739291841932206802733525698845,43885658618568459145632401547172186653,185766689859516818972094703923838785606533319965,5620110774492640000355656932250274089995293,6418725172287786330866095950109,809542689179429555705489742966129371892565350325007224349] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w49 : Certified 382613444 (27*(2*1506679313^29)/10) :=
  ⟨addBlock w48.bound [59870300562431285643904797,12165639671782992505162957248532135827651035698499101,4694783356731377664136527631887865170972709479461883933,1190367829611383875584518813034886240183015465087897112861,2695627965198212193661136078877,171429503989050795019603354431981853,94426819827899129440941759641793180570930355965725,11234892323261579069203773123442984028957,252273963469086513138189297129556509,24241102554583080818907438700181377362857451785757,1082807470127718941902696501273847100220574749,1570108751331797349920829626843305888910365] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w50 : Certified 382613444 (27*(2*2272413173^29)/10) :=
  ⟨addBlock w49.bound [2832527876278838250363708847299786941074205,15334039023870712259953100573,16852041391641449371660075716995468954397,5663666418957615377623858327402619092405277,6188184768565304980997044089126863592937857821380125,1014623433265375930258339565603101,168839423785622061914653879440575005,390802223727691420698370779279017454616120349,23603891959389164212389661,186034836718521516160487450203452264637681306653,16851980178101226715423473351148326161181,43886003725896100898463973903543241245] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w51 : Certified 382613444 (27*(2*3427397189^29)/10) :=
  ⟨addBlock w50.bound [5790535332603889385188614887879293209373,185631882495756448592622826173340866801954000669,371174041071002020958659763181599085731623800349,4694797971747742323884497817572703750692589512012533533,27568214981279042217726405150707848252189,276976922087408390994241871855329038039981820957,252395199291684532668730394670336541,1083504358391464181252975447035842444160076829,70997122168555396838374181778044787388148448300317,1310910730776913940411990170602013,22296496710199681688505035269547192552221,379478144945610660397380296639520470268054557] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w52 : Certified 382613444 (27*(2*1221079421^31)/10) :=
  ⟨addBlock w51.bound [64489289219111507765058008697552571165,47694347647001655898595999270092636673359405714717,16681879517231059055276725685504291179293,736284107863777037838236798457471151750974493,64488675200842340783502892336224340509,809552935247890379492268181638301344427455270312632192797,4226345879916708388650709032193015562702111,2832533040555296083003006436850599612189471,85756077684563206304015109286902172447,70906582536702362871236242672721700949470430432543,22296506975595247149358920064015980629023,86420691228947094268419447178685385247] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w53 : Certified 382613444 (27*(2*1793397491^31)/10) :=
  ⟨addBlock w52.bound [87116499229300950385117821038249577247,43895783019229579352583292352516524575,45225009705907906043921769076810648095,11064552260870804116670615987050609969951,17362402146544433638666790186403370044191,7057462972650735695387216536337204529662751,43273478125928190545306156053629307423,368322152599488793041610973178438143871094047,16509048733980617259184549503936011635231,23958890757097534728832608479170333471,21052286375106288227264562975,1081936315535717912465844010986751617903561759] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w54 : Certified 382613444 (27*(2*2634180149^31)/10) :=
  ⟨addBlock w53.bound [1446243437063883559343292523672278974663455,1438748906065101166309790783504736881610525983,710836680155581618877383620757791,2876108025787564834548976526686212653648927,3210955691914880451938030108726766679390796750419463711,277154107998482180136258587468631852086686583839,64488432609312825697389548619019389471,725134075556739506524894446968540139475110943,11407461950601488310892253317833031224095,1081936378450717784432061522404862434467974431,1664110500359421985461680656419359,1482313875664238745401997576827345630071327] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w55 : Certified 382613444 (27*(2*3869120609^31)/10) :=
  ⟨addBlock w54.bound [418183287337686177863092156933671199,1309329948853925464084117703559455,1439620028843938167471523943452974698223308063,7101699680269064679428922762340697049467935,86503767633298418335569562152813923103,736276827074835447840643134440707655549914399,1653493305232969307269274190154015,16679180161126681247920016504356451846943,2834596001892731508901995647753558382283807,669638055594920084999708611119391,725821991581659630424514755583373753475206175,1126720179778428963758716091074897415357402143] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w56 : Certified 382613444 (27*(2*5682957491^31)/10) :=
  ⟨addBlock w55.bound [736279613748507195916523371797013770038349087,272717691172374013898758451042126367,2735249703315578048196521953311,3114402283766704216422233358054351834747512827696058143,85807999694561658029793259441485450015,85787758839780594739748920821296728607,1093086690790802983758875565659248354058898719,368454403671622526230889435167825497522505584159,43885686100492177422293828099967748895,1339115963931617862407367007865119,725661858855977741511700279238494005060242719,5620110255546432512275928948712771295972383] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w57 : Certified 382613444 (27*(2*8347301747^31)/10) :=
  ⟨addBlock w56.bound [506371194936815829072892204917918495,1082807446297711503052661782972437622539488287,102898472902462011254424696901737159066926124319,12165636774021035220569296055952598035324130553564703,305279291114113551896118752012063322060753697685903021248799,1093098994291284350078382874767338632023444511,171428292822760803007229595898415647,1795560145710372427705175207049833522672635423,1083508419204315999569112855824034764557847327,7057465631109157487791495455484669015035167,725139711472972560119914212304670614352629023,659972818875892319711764038617375] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w58 : Certified 382613444 (27*(2*283464491^37)/10) :=
  ⟨addBlock w57.bound [11088457281073049768599200243348640696863,186035692530055797477657193575792918827537861919,5111492093656669801708833147167,3114472446237533919949806564672400411943289700833496607,5790452134159707446405841870589065890591,1584175027330722172058485821871792898446013681479781919,11072506211909762867845449710719565237023,1633054924855259995143363543763487,22123696869152204438762961926622326492191,2876133078599615624749190152027002741525541,6188274908166481821556009941368268684182796140482085,659496832772358985744903346129189] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w59 : Certified 382613444 (27*(2*391005053^37)/10) :=
  ⟨addBlock w58.bound [47521756349171879736143100671442439298167075048997,1438800943033112517384644767528042199583781,797292997012477980494240622100036010397057750830219202853,3883440982043048565605693065253,334996792496024708015170207156517,169201011985806708045665752293771813,690081418663587406620317942090021,1309009912701346583853336782375205,4233882436540045095955987850633436887452453,4226324365474794781578092472743382316289061,1309326174684860020817005324077349,48253828742542391038691194402872089216518902320933] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w60 : Certified 382613444 (27*(2*539477033^37)/10) :=
  ⟨addBlock w59.bound [2576198112688507956740060940325,725662020980133152851132431755095327855283237,16852228727384069962366511669650088463141,407081320443155716977185542324167898944329143322704941349,277198709446333854500291315864601360629808565541,24137992462284398659095897492030451294700441112101,7013906819181103300621657386413741413567781,71008543070254032238318853888406007237407152607013,176660193859118005012697473882458405,2578127626726249671000596613157,5620110380800611475885190811773397779680549,59870517599614308283123493] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w61 : Certified 382613444 (27*(2*744329039^37)/10) :=
  ⟨addBlock w60.bound [5649470892088141403608528203614696311333,48253118081254819918390686894064570035452680801573,85756118719942602419473660138847144485,342813845757240115633199735596845605,48254155980184776677234350407901378996480573247013,94514787886500925185055625257686030045076589605,659974656386614306929345073186853,401958210975542241551956503682025079813376805,43222732770070830272502653021504867109,11235055677787907713819343054455044115493,659501144378591334670738971232549,1444924779607507071690849592431983164853285] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w62 : Certified 382613444 (27*(2*1027045049^37)/10) :=
  ⟨addBlock w61.bound [1796431276770172390465364333635412592293121317,5620110535596596651183625608194052277603109,43314810031380230693045720628415498789,282733076660241084339116671599638600934677614117,379477626546367952639364665081943939944614693,10218442264707370161079519269,12352652526954143998964544218004733336694401215958309,340217700459090500824699878454790437,5151074583165168945972425721893,188486519268492422418747017955978595278997097765,43273261673695853235026898380791810597,4314218234870658670307562647594826950445605] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w63 : Certified 382613444 (27*(2*1417222871^37)/10) :=
  ⟨addBlock w62.bound [15015109278955951351445522213,276976219229015956945045954495509731932870348069,690396453181270580492171071523109,5622154638711072768123771630492714025683749,45225241115605046188652157187172534565,418183279222946148659249285052041765,185632552171559642383484580938786719932866301221,725135304433297489773725691126602897683713317,16509048321241816727972868899841583680293,43221348690313103640702149606484937253,379477639838456724130729436247089108148882213,335187499512965136358654733441501733] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w64 : Certified 382613444 (27*(2*1955736371^37)/10) :=
  ⟨addBlock w63.bound [736300441416780691358688324048790409732623909,1438779011014680174865841665410189430819621,43314283718979402358532266583377906213,2876235629079011914384235031438580388137765,22123738530054353411641509488949399063333,16509037773161388236638492025807768980261,64540517469196107436813807557731879461,1438779675628582437503564405669430173568037,24139074204976424713410906883949554833380084092453,1633054305971862803888139574249765,418264258502709131482359948425366053,7013906830097677773078082288443984827583525] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w65 : Certified 382613444 (27*(2*2698852181^37)/10) :=
  ⟨addBlock w64.bound [22144964515699050125697396238370746993189,251909993415924095643565232039987493,16517262602338961471661089451034880444965,11064665264099288898050537285086810409509,185635159933391297963946612846702164844632018213,3007440180945910101225986981850922155707173,1104413368647665360880577991376858024090733861,185766356480584038511211418249173055690951559973,22144964473267409946261749325997465865509,24138717392372849681250036315977337387843636629029,4269872530599481690260909991690695505808165,188486340112642684286541053712174316792292641829] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w66 : Certified 382613444 (27*(2*3724501013^37)/10) :=
  ⟨addBlock w65.bound [307676549841603260632727041932132688577198782175892345131045,337581304135350266605877499001899557,669639893776038512857794414971173,11577827751054999374644789149601750387493,277377115429200435930882496132949593776169618725,47624769326747682684294281014870716495278286638373,16679189906825160908222595739969068927781,1083852806330541013241472782371619879038291237,1328995886154235485523233701824805,85787352681927050438890467945843854117,2816322205405965055109959845669,1318690064270605906437023270766885] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w67 : Certified 382613444 (27*(2*580117463^41)/10) :=
  ⟨addBlock w66.bound [179259780503516208420123184136522277,12165736812595222752539343367409722359722867876367909,418264251031264528793915604649576997,194240459987068251998087061428040635528521387301,11234892242131331367974367907588593224485,16852020416579356249313924138433100319269,97149113753563868687892547101987469300061376037,72378833267287510804902980857501119818950613732901,725133732688797858778639008624631288783113257,337621392320968491430699154726127913,251908085340576174827249692988738089,2578033335277217081363143002153] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w68 : Certified 382613444 (27*(2*775622021^41)/10) :=
  ⟨addBlock w67.bound [107117187433026723770984075329119390505,252070184920127450705054583721888297,1643194265456098954845842823383593,16700457544615874036909799618638751140649,2835957131317300279814436450909746316643369,5751459248853396870798504688908176806055209,22618963790271032216632240097658604073,1440820029973015816932094106096219273366569,16851979192898726114640700096557089098537,185631849828650147115140095652535745356010294569,259819974857347907489792889833064745,16679181429767999202877205260821928282665] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w69 : Certified 382613444 (27*(2*1037121551^41)/10) :=
  ⟨addBlock w68.bound [1526593118698053176333917202482552899439401,93586882337683238038924506123930153,747603266070054731773782883621398013679045673,725647767674105395701583943446730600889519401,11407687014443228474180557760532417940265,16517086602717727319509411939561650719529,11747753708287235705306741001014308309801,64519624112820567669980104932534848297,11237320432019559149409448626957361548073,107075647627076393519145126400003345193,6577802894595004198204785756457,27411365793324887763369872982403926264361] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w70 : Certified 382613444 (27*(2*1386718061^41)/10) :=
  ⟨addBlock w69.bound [5669110915774735131466620073385221623188521,2920347833350002499718231694296274359618601,276979484401678637064596938291470272015038090537,3114386012496023049058330173147000520248795503753236265,725126518236076952385482047846012050564517161,984015332203870266755237843372329,185769477370955663534290057596946873982042967081,276976416112176572222858857065785250835490737705,16532995271967633656406153773113017830185,25287794234360347567412931927812934185,16509048199586956347370467535508059654953,7062907490564570814317378581496647516228649] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w71 : Certified 382613444 (27*(2*1854235319^41)/10) :=
  ⟨addBlock w70.bound [340217537123611589144954812460763689,334984675349009040570715795375065641,335471453174804968252332318919297577,5230931557113132616171384539433,11234662006613774463305706616945076538153,4314234268682409861119605490939407701969961,1633844730572211229786000637233705,5664349704445031461181330943791895883222057,4316148357036752821919064613587605705788457,25230334043460798533436901417,7013906821051406177199380222013136544533545,20002949242881305956699801641] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w72 : Certified 382613444 (27*(2*2479405319^41)/10) :=
  ⟨addBlock w71.bound [94291823972024363406805521480375398881166953769,43886170464958568071100115662593395497,11093856945919916847253744460583556680489,65153085695470329177587210757036772137,377106043399100469689808770348172299201758301481,67157271596737158947758172757286521385,86420692628256490690315999125646281257,47658772082073825357756762978218845645967349583145,21966847965056921905518486629321178680105,16509225575834568030761505815342139116585,18195771397383449089278309904933901123985369913560873,1084552450699182885812485142473264152261496105] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w73 : Certified 382613444 (27*(2*1196042927^43)/10) :=
  ⟨addBlock w72.bound [21977481787299214841130627632076486937641,64519623790965838197840517269571439401,3114388561339669729011247416628967275546278267256246057,24138394035647971388336802498059158689109404093737,12542792861829599082091600609029526849528370709073449,16700447162082149640613641199902920608553,64540395772262606152584581287957695273,43273586034990127936170536931905047083,1339116585081378491052100725442859,18166506040954714820831092316129856172501637361635115,46554478762992462847559685664400410923,5622162853885738415003640160785437414591787] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w74 : Certified 382613444 (27*(2*1577934587^43)/10) :=
  ⟨addBlock w73.bound [1507271853103316876913449699371,72378745324032028211023693432546441852014323895595,11234984537473904966050766430777886182187,254505192531972774758589878137588011,48994674568803563328033535022388275972963931196971,171427347055875557864737093508336171,22123696829588413268538700921746145741867,11748034417153493270685737877234106043179,3925514062755412813647720679467,747600084996019149576006694531413034967042859,984807623498094019326669212027179,43221880826544464068579876515612920619] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w75 : Certified 382613444 (27*(2*2081768639^43)/10) :=
  ⟨addBlock w74.bound [94513394199039599144473535318279301736605092907,107771415575122242000013004332042226475,4269869813209572224081855703756264562036011,335187978523151409473790479678638635,4002916674088544012954994935851,16679179201358886926769330285798316378923,984019079010402266728273589635371,4233815892065678344022109597432985732975403,64488987272108590993611546183289866795,70962913401238361767391565793548574106984234683691,7017309642895525508700705403356904898497579,985471785325305730425087220320555] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w76 : Certified 382613444 (27*(2*2746533161^43)/10) :=
  ⟨addBlock w75.bound [185769434495336462452263904113518255434878880811,24138349268099165604931655718488444464131791981867,11407520417744803882554284113037005359915,736274766066297626205577534126675660550507819,52251000394156800783635019978366864741535337345882533461954603,1482334478697275614922132512472539923024939,11064521441590972033764141648831191255851,736277529550164534301169730181860908997217323,94346893603381418802585846014465296637135046381099,276975702026250824375914416934777083703572892971,254505508953180322538469803733486123,423294286770635824849127666261625387] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w77 : Certified 382613444 (27*(2*3623545001^43)/10) :=
  ⟨addBlock w76.bound [23293658306656601467216436719163869739,252273521523264673980807906422753835,16851989021192232936818049563171626748715,87126884304539218696770188898016102955,12165774790850028543891316494121034340269865289846315,85756077367638504285772350492485552683,1329450142297808051666558600546603,5709944799689455403719549920738182770920747,1581954240979611510463773643211411701425572330275802667,16851978840690236555341991844746258352939,12165569267182278807826886405085582838025155721498155,33193507574034970501840253920342262877227] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w78 : Certified 382613444 (27*(2*717232541^47)/10) :=
  ⟨addBlock w77.bound [16679179322935121413896777122359283485483,251907926842468209913450612939884843,94425581558910672510581194327641762044873739307,29870162967020328621049186347,107688379382757929379684043641365269291,277198878224176232584760231085520204574196829483,65828043600326161770939537260185586219,64489527530447629044193906160157526831,2832574921022556827098321585034939036797743,70905960906149502112795027981470450196501202538031,12352888992819388379229352722309228372489473722879535,188486350488521516995203297414105529750145797423] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w79 : Certified 382613444 (27*(2*924113609^47)/10) :=
  ⟨addBlock w78.bound [21953396696748468223767101815936583983,1104411307721196287721099003666764352774147375,23959875721613912058391325368023714607,46554793288272755144466742965215103535,4401221690421414373064684384941617626286895,1004456839014349425963237458512431,1438748254494154092043899629105350634386820399,4228390149497477180036768916975418088033071,5638485492331325978176391507191616165710895,4270550387709408434098636523466267619560495,1629843995580053188391202937909870809603802117371924271,257141265765437811579010471186204975] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w80 : Certified 382613444 (27*(2*1190573327^47)/10) :=
  ⟨addBlock w79.bound [1104411326984617614524753304870451797091618095,22618965057907108428226723420576746031,2835935199315789292430266195463842379401775,277377110303758694021377940089503216208566094895,4229727352739545375011060132419406833978415,88354021897879984222860372388809007,204105515958689538880620544000373269691176423439547195527215,2876076370990322934244810724150852066282543,168834621348383304808286405573151279,11234703525322681485180539276481081314095,168834056101694340996886817769982511,64519868706095566752281026512078441263] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w81 : Certified 382613444 (27*(2*1534097177^47)/10) :=
  ⟨addBlock w80.bound [11077854276229939648915625184747481926191,1461223203087805114379002982780127917889621295,64490419915001635068990474518942386991,4229735196566185927842184786460426578496815,335188457639718949016493864456358447,2832527790567943051615894383839471857240879,984019079595458337496731556317487,64644483572291251390305726894329629487,24195429581248933685883791945391919360708972973359,5620230472166964935539727601411243182895,5633040984762908090028675107418344677248047,23292978694588125511123311470509099567] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w82 : Certified 382613444 (27*(2*1976513237^47)/10) :=
  ⟨addBlock w81.bound [1482355756728855932778750836446272767200303,64644202451878766776821758593078070063,24138717913765023412570580087306369901940699237423,1389821990454198915608278575811119,335187498826226722732354183173179951,70905824354924384072483580886115622788259715943983,65828207458091620810389199208275446319,725133732627113671921291621327778337765133359,22047476478549677146253807649436928559,4229719287043964732508743062866921032846383,4314109189770163213355771030552997285399599,16679241244702386725082427300656850340399] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w83 : Certified 382613444 (27*(2*2546780069^47)/10) :=
  ⟨addBlock w82.bound [5790543121044206019774767776513180503087,64520556050671632203730330572941232431,252035514516074425135362052004710703,22126397702344027794283552832381694446383,736289719874192179741642554506335426395704367,21966848164964463739372666132055859071791,1439622104864475408051908776128257281532562735,65153043860534708241540264815817198383,1629890763631566575205405468526671836246079015966674991,1093088724426683390768555731750596521417706543,5111470249206986425462487714095,71636575173584650484980275078409789474644733267503] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w84 : Certified 382613444 (27*(2*3281741261^47)/10) :=
  ⟨addBlock w83.bound [417240249941492552016402913830442610281315979246718226479,1482335143312012846651468583575461051960111,3007430518057566309091867187519493852171311,70962920201576762639788040465118789010931259215407,16519672370354917132878942573021053127727,24164497043132401245006710277089415172442808610393903,71636533318853365329121302287920252493847736684079,6366669496184982994208045799176635269715096324345647,64541004247026595076903981742308264495,736284636895994324761728535649886325286439983,2576275554730648959132269479983,1450072822505342818629995909214398745810505007] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w85 : Certified 382613444 (27*(2*4228820579^47)/10) :=
  ⟨addBlock w84.bound [73840199625534915341696163928890442554111105896239,65236161017917087246512282582388902447,758759465768423690393106608081130628989389871,95020555053178416350423280431699678928261884350255,168953032483331783838383331426896175,188490125409631149289130663128541489452851989807,7766222904790951316967184468271,21964189473733769496435529838401863355183,16681837988522669960947576519529626405679,22123708062504011354229333791978818702127,12352891802538386565486392587335299668390048744935215,47522721634632899707564679983328722151640645045551] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w86 : Certified 382613444 (27*(2*5449258541^47)/10) :=
  ⟨addBlock w85.bound [276975706942435763869306065286744223402352119087,371530852288067975377599874880110278213498637871,88424925083459994117910199240271137327,2963882709215160253125208669609687148989231,4314109240775127871885917922705094997773103,5622159955935847781865841933424861729066031,7017312332578817020048455842030006007172143,1115574609669296355454304052823145726859741999,70906747483475523771272200206019876225565558509103,94346939072629770772485362053359035362381248138543,1318683262849370542967349809449263,371620057315701378967417289554506581605826891055] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w87 : Certified 382613444 (27*(2*539211341^53)/10) :=
  ⟨addBlock w86.bound [48252504419077104503954517289730860855846818745647,368321980017601140786843967083351297237650479,85787271555619231560983047877086612271,1449899286611461020734805980700712118993357615,185854857113152097286958255964902604887822765103,44561275654659021486399339514057525807,1516975063334772177241372053647838383792917551,207242922098708874730822307546977083386076237002946419822383,6540043295916393258250767239471,5151077018432840360076555258159,85756565418073722681578401398480898863,254828614890935823177082930230397493] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w88 : Certified 382613444 (27*(2*674979131^53)/10) :=
  ⟨addBlock w87.bound [725133732678833816410603380907702526786866229,43220909804327779033959981844122241845,87095689953035548876485936747728407349,2832554307611958053657159514285401026923317,18151891035381989829288975909344002054680647198117429,736289549722665160815894514924159598557989685,277198715071626158509598245159817696258277838133,251910786016705140389569620710459957,11577644337935521388211561209307872037685,431082731410526322678721029811407413,1482377013991541921923929467575190998944821,21953555684460606255431097678287326350133] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w89 : Certified 382613444 (27*(2*844937801^53)/10) :=
  ⟨addBlock w88.bound [4646967975685087970643718649887542048024298033786327093,251911736474192969988296166741969461,5622832645972743821552056273498667035462709,4002894988977179819379774130229,186122476965837602727072331823499256363305340213,304672437848075534272053,282729461879916241024851732209412799737513709109,2834575048352428687017135204839847476923445,4226371495930720831472180458666505689041973,2832553674352029954901319551751773846834229,12542701342000597545151147948950098193625361789685557,6460815133403858036832189745461] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w90 : Certified 382613444 (27*(2*1057691093^53)/10) :=
  ⟨addBlock w89.bound [1093260935153084906009125320311173504562957365,2656016226235702882224781199413,43376554480325124536055598286472809013,6133309880326626886798998220736719948341,16679221050942941683977539203883550706485,17192386458264166296683576088408107715381,1082459669818800086629799972447419538384686389,15014911940049273131714938933,12352686782118340913295054791197995182755934881779253,1093109847705256547385738195749428303967358005,85787271230383095655124050922167143221,43887510291176897159877902315105094453] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w91 : Certified 382613444 (27*(2*1324291481^53)/10) :=
  ⟨addBlock w90.bound [369889830597096973007055788356459501959973941,97146274437649986838520917289353210996365921333,2834590916011625931564072545170789387930677,47522018648519668696137392152439184087545054694453,64540395201890185345557406228304562997,16517044578836318648254181575443558239029,21993434065760764425507206794770220780341,781059828191112628080459297721100348255177781,86420690723886919942586750681976736565,93590685289482641195231911865158197,2835977734348053009273472687271897781832757,340217544486408992378325603040168501] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w92 : Certified 382613444 (27*(2*1658078789^53)/10) :=
  ⟨addBlock w91.bound [4269872564812396236433246861248971246341173,169039395363102090450289381614357045,168953513268210064641755661945735477,2920389693565493195067800493190497594838069,994159045843299486094625992149301,1115570525616238007690862548956551336143031605,64488432239477021035321845996144626485,4316151016141935492638011774896152861674549,179257773811165448683273053192784181,337581940446204632139134815984880181,334987200879295548293017242634549,994188757036892158669700637460789] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w93 : Certified 382613444 (27*(2*2075898719^53)/10) :=
  ⟨addBlock w92.bound [70940078259393563609329633616602194210334539058741,3210915264208772839955270333840392969910939074147323701,191385970572312058165767225582925213204422003765,67157271461959969242352331424959761205,1104411280080713668778039303549919186110320181,368327596898241885886293581273891081668070453,1633850330450158618769973800929589,43272746731133536407814398162229725749,61154742596484666256459573,984510012482078168525308777138485,45245901775590466054129816098660223797,11088540693273469924642546612066505526325] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w94 : Certified 382613444 (27*(2*2599171331^53)/10) :=
  ⟨addBlock w93.bound [334984841264991889800261485515311669,725150068817515381018304829095127006897442101,726004858123914105636067754486836785387998261,1957570992933943933179645011888693,20572197094050160670345013,67157314696228830576855005968438987573,4743419208396870683744642481514523482927424599176843061,22126355325140681837893297592519375785013,16519734785151628638272270815491899198261,279833979784432103330717056742858397886441918005,736282931502507600872283299701459889511140405,1438748225336931674110729787835686788046589237] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w95 : Certified 382613444 (27*(2*3254498069^53)/10) :=
  ⟨addBlock w94.bound [11064521797008492081056969755370248014901,984025268766570726839674143967541,758751775556836793034477717894108954390498101,6352000923196956796418066229,984521063827892937774554848233781,279837514822432999972131266521707926677665287733,21985467542556444753501369720388381903925,88425202693997067195002165065954167349,188486524715669073659502401567710416226914864437,85808487382664456108914760187823065653,418264725774015606101642483834620469,22123769883288415983290881258861123930933] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w96 : Certified 382613444 (27*(2*4074989543^53)/10) :=
  ⟨addBlock w95.bound [251908566896181992989614300677343797,85787880456327785529095427436895341109,1643352102838985649198094975568181,1014598152239352992473161566587189,2876131718259682899510917998078732492147765,22619288784169326294252339333742004789,24137992473003293213923490386382315229566015049269,16532964527352515123833067840368851094325,24378115716511119530068622264214005808368593079605,22123707252475173716614952760050005642293,725128312166874050848087697692615761260645429,725649830002079880492248152601285439058021173] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w97 : Certified 382613444 (27*(2*5102419811^53)/10) :=
  ⟨addBlock w96.bound [725144624299685532743796229094319764164644149,47567425482301111453301777013004055291310480231989,279831233110465468114317040207383784178051386677,277380262347226133291875034324210808498256547125,368720959120410323093486939757656089776139603509,2832519978754273779616122329197787613957173,459663398024877811266451066850043934527932402997,659500548320862254044493406865717,2920367813227818802534390710352860310211381,11078040620788297855884747253324641667893,103974011355952666733660557892323893,276975701994348527669558538241455191748398615861] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w98 : Certified 382613444 (27*(2*642856637^59)/10) :=
  ⟨addBlock w97.bound [4229724694405244527293675037280921891310645,67821883874658117615678647763192580923,257140947034563246207249935867120187,2876084180164232751986753544554963409243195,11747878322931795645025667195069848291899,279830364344758246591760316764185161424394325307,44561275813125187631532586835293702715,16538281154151432110761773928091711376187,4269870121248430397096878232392614729157691,16533036668280300060082381195848631257659,5625554803845657869431965364025292015471675,43887265554144952034212914993665870395] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w99 : Certified 382613444 (27*(2*786477101^59)/10) :=
  ⟨addBlock w98.bound [81064239704328676697769787,1081942463033406716029270076534752964434529595,725649150070605926947256024631300808964377915,337581005767041450238617744176777787,64488470268509322025705052245732821563,276975694692239735110884114301990451506085170235,984017822303606406402698759178555,2578055091180109344843472767035,1115561689889884814490435250749684039320800571,107802570141108688706936644710787648315,1081936335915425098181354459467700782272810299,25073145204992242809410881595] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w100 : Certified 382613444 (27*(2*962323781^59)/10) :=
  ⟨addBlock w99.bound [2963923935423228404334079914944751939554363,3843819618376480486516643465019,7017317660039358252885208765156883637668923,1082473301511356508231345192626972100886596667,1318675098089102248076284881734203,984498144862306254845863746668603,44560951136734261439721012113159949115,335187499454860991588504831391238715,5963002668657214090151771292580744464955,64129866771151462365595451,736295004884703251131953961391254776037706811,22123696947960404237659540873448641727547] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w101 : Certified 382613444 (27*(2*1177456307^59)/10) :=
  ⟨addBlock w100.bound [16509183135131429435463235206422505917243,45225008438295377309218037354936601147,12258395081043441405297697941239590882107,15014892829413813552917710907,1439271579503481973796073048121532390068653371,65153043741104697523939156190046652987,65153083532797494373706661687047949115,1082819709594259214158423869327149943426452539,368327424108989600003635005881501534489349435,43315124408625301666072969424013429307,197094443592880803713883760456989273177656593467,11064562979966447145446872117152632474683] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w102 : Certified 382613444 (27*(2*1440839441^59)/10) :=
  ⟨addBlock w101.bound [3963285667872098967171180857403,1093089452030926347308283455055933546890202171,70963181828694157914077090312898194363378982784315,1643352721818721874196806018337339,16679179322972259778337736925089120848699,279830714949310500453908047291319821446815747387,86431081505574784845593160971618945851,191385441927705253153323761688954801923106868539,4694797971970930806088801898996173341338079057864625467,64540597408567349037708171326507649595,277377115928978898835601180508496046290595810619,66492657558643224649488353902875183931] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w103 : Certified 382613444 (27*(2*1763157959^59)/10) :=
  ⟨addBlock w102.bound [984508155577627048398876068874555,1449898605992045556696373514728736995496234043,27398084019184774266288444507355179584315,65153531788401471746740810057857698363,24264294289678247094814462352045347207431409569083,252029791823302969363774629706795579,725124435418884320102868552972482889434729531,47556319669696090293760772510359633322924904746555,368327424109379006744108570974802194155506747,66492656290987565484792384905875622459,3210955029722423587247144405909614618553850409365213243,64665211384371126335710925244758166075] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w104 : Certified 382613444 (27*(2*2157584309^59)/10) :=
  ⟨addBlock w103.bound [736289552381445979040464769206498883923545147,85849539023861751614085775970316257851,27568214745008122021627265881277856549691,781065442808141362749225457373564913235070011,168993463145330227743878717410445883,16679189503519414934792546210968905648955,1439620076529994895264189965260963329813974331,368316535215969275414835222906821780928138299,1446264599807437282114517199423434864134971,2832551714275927153930703303863140224666427,22048126940511464677258427847571344187,254504552536315276514793459068635707] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w105 : Certified 382613444 (27*(2*1296327803^61)/10) :=
  ⟨addBlock w104.bound [2876111198261465184541388434163767620734013,2838764692080967975311517733548790360509245,6473675445682683428360107461011875105597,47218854156878714501527881633299630909,11234661316860145896915773826443784948541,2850892485034636565811105364766237602810685,103972863785535761595940281823332669,20121394974921851304182220861,18166505694441590104112466643187135965092029559148349,4269869906670757230679559805745240029596733,11247954255972877108138254427908425059133,85756117774156091729321164361126709821] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w106 : Certified 382613444 (27*(2*1575867341^61)/10) :=
  ⟨addBlock w105.bound [17022120062180269689798492045361670064957,1318675090504382301049889883490621,43262324192073483246633905554416667197,100042581739609613971058473288962619194613763389,4226316422495528428338553468248579121679421,1093260955008428406917870061141918728503758141,94291820569761137739588933202711928701545679933,1309012997842545088350933836564797,43397322400108985919841482124463770429,47579457170258618363752508127197357530639936982589,725128631101114502112479570395492884856114237,2876753861969158776180682171827283741707069] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w107 : Certified 382613444 (27*(2*1915617653^61)/10) :=
  ⟨addBlock w106.bound [2834596032960139098141948532323907107753021,747614149552211642980572241913081082346278205,11747891374605308041766683901966328597053,4314117559732415473908993805587591966427965,94289804229065788564607262934770209406647144222269,669638036252297481841663495702845,5707911101710463824453448313062214149278525,16519682633256654898436484682517316832061,335187500777433585870413010252532285,11072638725669916820518064831546145311549,20433287949359963097139841085,279830891080626334788431825365721395159133130045] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w108 : Certified 382613444 (27*(2*2328841769^61)/10) :=
  ⟨addBlock w107.bound [1318675092837822216331393861880381,5620147396948401839275513448214526888765,276975707438865802865503478079962042862657801789,727040925554341786218013483337382030092340541,47521755002334344805028093277156503159129611898429,3114385732398664054694087779747566585322603558976687677,2835978481998080456341447052748351380589373,1082808139993906082145149558966819981435014461,64488469851972429074595024428981619517,368327604873609858738823244856443566633848125,179256827555912031899377615874361917,340339714273670078001550508339693885] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w109 : Certified 382613444 (27*(2*2831043623^61)/10) :=
  ⟨addBlock w108.bound [2920326565914624139457149466157684588612413,1449898597801988354952843513722222853957160253,16522332162449600850040575340203660217149,501138174807584553898035729159359037,4314106662835248106182743320365793069304893,97147666192449384898156924879372346983440649533,254504080883615939788346458655623741,335783979745468020285157816207677,252110749158965431381124120806623805,5707905878249534076094350883490528632441917,727737823872954092136750258967814005016431677,70940166108781449230422960887634841374564517875005] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w110 : Certified 382613444 (27*(2*3441651809^61)/10) :=
  ⟨addBlock w109.bound [24264294290201962562605630454667135195855660584509,257222880973134308867463629334972989,3883424115696035136330086418493,5697323102792345549408989343554497481277,174067066008268664213677613114526269,1796431271238216397197066771616305811654118461,64489286525496625196033073087397825085,16517156110262144993982571784855347989309,107688338816761937994469472599988833085,24138706065794897720636648167652827443203090353725,21964200094539382920472536443236901391165,262454937093484398937034259373165117] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w111 : Certified 382613444 (27*(2*4183960433^61)/10) :=
  ⟨addBlock w110.bound [2920347854045814442440120653717464368876349,129630985179923265751128672386441612093,16681837684319964612478059419446137916221,78041924131292185800935229,1439623516901797022951271561075904945253846333,108456798751164308136376194428840119101,420698141525680864570826529438894653,24944999104262363810258815037,18151890683318666526151958228968225751894445777424189,70962912001962863923062708010026934243137872006461,259818232166598649176905316637542973,11577745364068146129740704795317963524669] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w112 : Certified 382613444 (27*(2*687220601^67)/10) :=
  ⟨addBlock w111.bound [70962912524979767166802848983676584896568548068925,19967115948216963526755907,725133735264177550982159354449275414899788867,90992040558981486846038467747580227,65153410888245710656490392757246036547,11234692795138279291649509428232800373571,2920342075193551500757430215152463239253059,4269941736003021988674187687385453032835907,279874793593274959889021473744044492861550824771,259736967317741041431365457487399491,15169624930205463176286111811,119181003274792275001286262263202979849110179483203] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w113 : Certified 382613444 (27*(2*820726961^67)/10) :=
  ⟨addBlock w112.bound [16522330174813712313272367439348058491971,47523134765002407732466689306515207986731392240963,111759920726021265761324094350100803,725995620658456684936834557336667969397525827,204104562775511246796968637197908287707484618848923101106243,994156608686477335611713675135299,11234723959059359904591610430644847708739,368327596939868191981282094751955990510504771,747600063063721764505238682218039507595758915,107688338655788532171671097581702155075,43221066992400379670982609207613000259,758749755129958839209645844410079070638508867] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w114 : Certified 382613444 (27*(2*980287967^67)/10) :=
  ⟨addBlock w113.bound [758764689634201739710363424190832670934240579,736289552381080438984699794124356797460057411,420657573507650935702501562646202947,337580985360222461372662992742320707,24138003786735365253170981124483260805842437606723,85879567960273869736320476842363203,71637779458067283680276113625517379626280597916995,337581777623099813976262967540124227,254505032655789277694043803962116675,24138706068469535890890994550755212659901977792067,1004458726312818389530852911024451,335187661008281554451613571741321795] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w115 : Certified 382613444 (27*(2*1170699791^67)/10) :=
  ⟨addBlock w114.bound [128415987874110782439855049124110076739,335188135140497223645833543438895683,16517044415343489514611123095447965600579,64613046095853615893898997597348497987,1004931581539187878277990824216899,188488615421164955795263638965856988304716926275,1104413321763840998143611837554614220935597379,85756083412069900227858407721976138307,5266536763291431481568593987,2876173599284299575656494349871574970993731,2923032512975355990515943727434807727951171,107075648288759387351512180017448290883] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w116 : Certified 382613444 (27*(2*1398355709^67)/10) :=
  ⟨addBlock w115.bound [194245111467352277766750384539271452526769409347,1348176591890093880331565598787,24869802545253414650537663678632711586960533950019,18341875176089202822435261606284059497253914878873411,659990906129665914328167334480195,5620238299741214155202271291159610460739,85870676784892002644186009002169797187,44560398203066148401254025497743657795,809544932607634760649626483042824551643089904919971696451,63497183802247623404095299,276975694734774507192721281148328331812316843331,22619278326051875298976463891032378179] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w117 : Certified 382613444 (27*(2*1670305121^67)/10) :=
  ⟨addBlock w116.bound [168955735375208219462991351023733315,171429402016988549035429976679320131,669641548316033491337970458495043,18160713642890143563035049406738628391731739776192067,188492796800255836672239046060637882428812496195,1082808113476667548377105724478424420833103171,257141428535815695259712219534199107,78765198289658146215020107527792128504902696183557056209686851,460541776512368388933443,174066415302718286641422227526584643,725125072140461885878574736270513941651328067,262333085398701475151002869193705795] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w118 : Certified 382613444 (27*(2*1995340247^67)/10) :=
  ⟨addBlock w117.bound [736274786667469227088187661105491152218819651,4357665636049099398437974772672982470298691,1082461051429060772099580771048069259470507075,85756444832810376005988326750158392131,11104492108366697985962621187203281914947,252273010276393612949502053231692355,1004458687657006450448617900542275,4314109326483665937969043836346146256522307,407847591138043677930353203657243155296864009936872738883,2876088550060644965368997201057854246554435,4314145145482873492624397524049746173430851,11072973517198818501364586404092360330051] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w119 : Certified 382613444 (27*(2*2383385831^67)/10) :=
  ⟨addBlock w118.bound [797879632064542967235883104621024809196115150040102145603,12542975415546043156462260742372160090256784055275075,16679179121381773115752133762296755063875,70905956725458293640114794285169945093792441241155,27398083937738552020001720445514660252483,659992629505367658628637753280835,43221704422255469156153499585753582147,2695620633835774646832047917123,337581321442809314419639500632951363,1796431959840331997444506405087055180231543875,12174407844355135538130047660050058422436694287650627,6382205951317955524898664548675] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w120 : Certified 382613444 (27*(2*2847233849^67)/10) :=
  ⟨addBlock w119.bound [11064864123200869958705979168793404181315,279831233070502874222248527168066508398419971139,426012129009519807662398490680035907,1318833546773332727650812682242627,1082461706107741521920378128656667641367039043,423294286129827055456078961086368323,1083856889594326077790499748910918722104003651,77995145071946244877256515,5120745163858935628048376334403,6384681860431413229289868560707,4357662891433431839752532634075387963706435,6458972816082376791759648000067] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w121 : Certified 382613444 (27*(2*3401256779^67)/10) :=
  ⟨addBlock w120.bound [65828082584604419611143395435705469763,2834614764799023630257496034457265946823747,2695654981840990694095947237443,24928074255083885343958698051,1081936336081616934172151332781386801960389699,1663634510195095797290776937171267,118404581062906180747359984150495048656423793266243,725139347264542269649581128506444116642434115,187050184989790194192099408455600707,277154099377820418713058314723943601446218567235,97146274437566793463329864721946363545863392323,4646967975685087970394612443200755462457781359605780291] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w122 : Certified 382613444 (27*(2*1168094099^71)/10) :=
  ⟨addBlock w121.bound [1629867482368438211440496274927573520016352269331271747,3116693974442640991796403646733922189927994249699856451,725647768348768070467106384264485999963081795,71077051936296415651690394340990708280291526119235,185768129855473310099474099115327621670573378883,254504090765357072665717941586430535,136023136769694104422385735,185631860717685011781762459973937258571151248711,1081937017134428909043206150993923928310877255,85757991090021019432091720447494471,64489404567113688476035939326677682759,1438779675546283270354728826094844675820359] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w123 : Certified 382613444 (27*(2*1381247249^71)/10) :=
  ⟨addBlock w122.bound [43221432115394582463882659442627512903,16517055559497236235712989058467175533383,4229735162038753561882901609521530224184391,24869111744859837426832159635968062073660618771783,188486340453002732846010139230376341358761937991,2835920227043596985008633867805253931174983,1438800268073179937792284705655528132250695,16679314606604701751509612552476515306311,2832554307930923516604360521595521023151175,94960799371897055130013898491856887131207699783,171433517234366514934028881731455303,45226713429539988760306430110513433159] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w124 : Certified 382613444 (27*(2*1633371419^71)/10) :=
  ⟨addBlock w123.bound [3114394498553995461363362541376760669827187484355924039,6179331823894191698745828516496009452436399733935431,7649856541246847380268958157127,47624780494214662678654387393518525281544082361671,11237320097350556052303760034436564454215,12174497125308291712334141430350548746205129716076103,7057462973060186822329958514811053635996743,94293258605172306910346367532982396954373590343,2876073465864265334625549158891839699749703,86431075492714448678247026489121507911,24172592073736954060982897187465694302312371785287,16509048439581182836995901294994363190087] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w125 : Certified 382613444 (27*(2*1931588357^71)/10) :=
  ⟨addBlock w124.bound [660289712702596851196394693265735,736274806711439971628576156491134833644080455,16700447170797182230466241281143969352519,27741014376052232563664226810304881691463,24869813695620616898406814261064951468077238521415,171428274204186058371201369282251079,5151157232619777950783639717959,11234723373496954102857676146426681952839,747614149552249821165156472324395502684539975,43886277538415928947780052059541539655,2920312837249355828419695437388300373265479,669637675005108552954413484673095] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w126 : Certified 382613444 (27*(2*1265839343^73)/10) :=
  ⟨addBlock w125.bound [337580855357770615543402375765232199,1308571790368967121928621531400519,2834561517229157236806658826953741508741959,5620110387037376312050696328464883416894279,12352652906415222504850747681953086100950965507395399,1349257171076042119413077772142919,5663666532599407998156779418930499068038215,86420691201114070681148807715807759177,65153083527374253298656201534395452233,1643193673204791052293548335630665,64489161179424211006175458072626006601,168956318281770960626497743434746441] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w127 : Certified 382613444 (27*(2*1489998299^73)/10) :=
  ⟨addBlock w126.bound [335187661090663250130205423658928713,5622832503209734206876827765583153820273993,3162296584919919885617940732099749457876153306127339337,7013906829602736219929488294787583501077577,3118167145439297871914287396168360174862644095033741129,43220823605363697796043873194571270729,43885953337442326533688231874758642249,1339591364150147857531362924104009,369895288469889410614816883103037292249025865,1082807459428976541593056260397993660275166537,460064811403782325457368348239196965307244416329,18152036102344737454999883146241140431199834887884361] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w128 : Certified 382613444 (27*(2*1754059553^73)/10) :=
  ⟨addBlock w127.bound [22618649888395174464117164177636133449,64737659992494371273844192174911982153,16522340560635446183290991672316731787849,4254216885740839286368433766576680279280713,168838799902432029890093182279420489,128343295559635128254892265900471552841,43220785674842222889315486213145168457,4269880672036212421789076369951549068872777,90992000986163501742168753478764873,251910944151474532263138489979439689,2876132538601067896014630743778145853967177,15636280479226717664590760009] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w129 : Certified 382613444 (27*(2*2064779543^73)/10) :=
  ⟨addBlock w128.bound [1084027068881474624030908316690013133074009161,5709944820414314062181976480440523766303817,97149105586807791208131844938163004652150001225,337580825657091205817117785933023817,669642390831057926005719935551817,984519206757607320202894051576137,185632851998108085910821570226243402609715383625,47250006670379503607694025872706571081,1309960021579860390270865303996745,64488430971209905777265894034734385737,2876091851846027884955581580084853027048265,21961541440053626175393867959985691888457] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w130 : Certified 382613444 (27*(2*2430839951^73)/10) :=
  ⟨addBlock w129.bound [52250999813672073940883406104266014169049282388628679267520841,251915222626973361006777012642711881,7101699669851353580766342030821582271482951,5627596736979396744431950838601987461155911,16679241842944973249259084155800529865543,171431140551468039464134770697243207,15014920315051226605977798727,18166505683280671420401741371181408688045096957710151,4359704358076699994367173036722529456163655,47883508722685240166288061745623140937,27568225245265050553789164138894226950985,460064810717891269377291539106234230605243158089] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w131 : Certified 382613444 (27*(2*2861625401^73)/10) :=
  ⟨addBlock w130.bound [188488731613148918188747731225630869421805080137,43253151506066525592653817350657084233,4232446953300046611406726723270915515944009,16509038004129740310959141129341744515913,6657028639072873514489178032457,334984695883818253358019433141176905,94426978683647733810930714989137787972072967497,418548202275396430716685433793088073,16509038139474064967745048242345658485321,64490540427843128496544669079011658313,420982093301620555500084099907258953,5707903095492781176578393521504343575300937] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w132 : Certified 382613444 (27*(2*3368825069^73)/10) :=
  ⟨addBlock w131.bound [5664355075621729977634844476527795971099465,1104419451850745850736661529257305361153854537,769908337674187766413640573135635359791909961,2920326041380860190519656445775935462902857,1461223354611968101577915509149829086194502473,20121585163294200110061520713,669646492703009478601789488302153,96183033247798069957534461276129609,5631680031901143798071773764813962460990537,65153329121528581546570869511409044297,22619300826854987281369154038151187273,420698296894331284203869803118004809] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w133 : Certified 382613444 (27*(2*3965935439^73)/10) :=
  ⟨addBlock w132.bound [11072726670035243651500180997347516287817,44560395633721650707515491216341273161,503734324474847791104650350693517897,994157190151648292186765941213513,45889895344730594170392384096299846217,87096463863255122890741579102580050761,16509131851295156308488532550058437053257,725821354215910979745028590830359606547647817,1328974754191396287689073254664777,4233800173084576860292010471420947722603593,4402582978345986269479145106459636508855113,1442160006309926821700034979160447699979081] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w134 : Certified 382613444 (27*(2*860579099^79)/10) :=
  ⟨addBlock w133.bound [27803867163758263539550311544960214231050822683977,337582894844085460887479236418537801,107075647801717734778984865483396549449,371174041051708160693971971367266219261212691785,5790452580368983372928714288946063805513,1439619348186645628603750935814666982146116943,27398136064808458697328845066478513228879,168831673968977455040017775571831375,3162339547863045148162834876718870262806335245416468303,43376551945024093845915322008419895887,5644153978506859863252043680025541937999,334996792533284104765851699972431] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w135 : Certified 382613444 (27*(2*1000498487^79)/10) :=
  ⟨addBlock w134.bound [6382213279765933582590979803471,710361968844881036013792783173967,6556573499165765734646067521687668967266303070375759,8413828476731122574093469094516749743492175,276979525232893828220467523904030895239630753103,16509111020785755520039160125993268480847,64488715617108742524132870943508990799,27398073553472111122082566381088974244687,1081939101363882234855139225019522162855710031,340298828210240618652297841420863823,65163672954831964342347520754214832719,4228366148145812766149203411290830706773071] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w136 : Certified 382613444 (27*(2*1163021861^79)/10) :=
  ⟨addBlock w135.bound [5191307661104804776239659812943,27741014376378888508649807373908936035407,65153043437953045409390697435257441103,64488470331676612073807988671532305231,690082407258793285389752921163855,5623513162931445992241203529322287100267855,48994674622567951528457471456114774010996670270799,204545741890099272506570057938589422701879703079334416289615,276975696555563277503040806795855267467778264143,7015951203112712880166427208609193638955855,194240972974499353522224014732317129939882544207,8954645351986385220302058752335] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w137 : Certified 382613444 (27*(2*1352019857^79)/10) :=
  ⟨addBlock w136.bound [262333112013798264390933333238679887,11064562666222923618591649747767776447567,16554231766120896755316291632686338214735,188490257439104408315911996659705770799939652943,1472373583571534897237627886388870195727109199,259736935151200035180152991618370127,1093086770466638520925829314352030089455274831,44560557927097297536995815504928901711,4314122762413867720970574323693527698705487,64488434040238547607928257872813951823,379488869156481614512655507421191724161895503,1014599281529688531612905914435919] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w138 : Certified 382613444 (27*(2*1571846189^79)/10) :=
  ⟨addBlock w137.bound [20121385643022915113167685455,1004931588721944339671307934959951,21953566069380364564857868150276506979151,6538188842339324115475734268239,6696642710997970774822077532495,2832517489047285748116698156182290742447183,4316148274043460816338390632200375116565327,5111535925855718191079240173647,3114385826998424493150710638966018914339250861824479055,725129176681728136830790254322193885404007503,16679179512723416143192393219128478206543,71636665726805733133744800326694084984871152454991] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w139 : Certified 382613444 (27*(2*1827579401^79)/10) :=
  ⟨addBlock w138.bound [725651169842926429953108986476442735434599503,334985153805800218170356949134281295,11234661651519320431758492626114113112655,12352653608366024975587280344986119200603422206005071,4269869957812780033916022169173240526998607,22618660346415914753161276001557350991,1457175007164474796010781507572807533792335,16517024102114404681801104351733011778383,15051188938118959004503050319,368498127275383611244192580502164745779217763919,11077955637653017193924866287376385510223,5191307624630691512111805172047] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w140 : Certified 382613444 (27*(2*2124887189^79)/10) :=
  ⟨addBlock w139.bound [11064584826116229610071542728188685650511,94422795990608632337601690670467745034709568591,379472352170328913825893384932688806412880975,736289557697952352814835147523407640534650447,185855390856678142421718690217228217831083281743,6303287512688112393513644621616500116303,2834616615224082458483841424488934309825359,11072620765512078593457313991401869741135,185635676302536296515442155424030251075155332431,21954349794963236532965734088744700495,43221674474633732065173356930976779087,22123759621551710968832239785112584260431] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w141 : Certified 382613444 (27*(2*2470487189^79)/10) :=
  ⟨addBlock w140.bound [43273261521409890790792756052037667407,1034880511297187583252910648133967,5790537807054159820700835695076345318479,257141750851149411521493956664691279,3162293500515067862896676176019266096137720046122372943,22466648317512057736426593454208464915023,252070183940276604662816230539725135,70962870367779756001876245572962097237872161918543,798240579860374379598913156951554010550909153753003659343,21966848086073299200394674232988864547663,3007480088773856948547171529298731486874447,1093089436978599567894386132359501027814214735] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w142 : Certified 382613444 (27*(2*2872408139^79)/10) :=
  ⟨addBlock w141.bound [725133732616038206770301631622059433193049167,19966652211180441808600893519,186123501754418676685954919228657443803771899215,16517024081356028813209396558551930702671,85849660267089623089934670791963642447,2876154398170516714026484607690244502916175,2579334087653867411273540634447,16530471806027082829680795320152312843087,11234803851399407037165302560000744033103,8419273005075040117003488866579783340461391,337581310319511108112797911170484815,251912370258429119164148378278365775] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w143 : Certified 382613444 (27*(2*1160455187^83)/10) :=
  ⟨addBlock w142.bound [1570127339746982231525832137297660777008207,279830188078575220137109028787294123382132248399,85756362603468967494441009659075824463,185639817538941449960882040023725651411682659919,1339116582619162932194355880266063,4228358084311526752903756273904963999173715,21953587080530295110130628863088302295891,1570150082006285559508142733572116534070355,417240065791279448412902219285485553418072559919405797715,174069279432950318317992791108421971,65154018604610443221978956829668215379,64488555289478975407166832661235043155] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w144 : Certified 382613444 (27*(2*1339301147^83)/10) :=
  ⟨addBlock w143.bound [67823875765829157815382665459319769939,17367869815211887338315296064475117455955,369192932517659281395025885204238304107105363,3116642197397561171213488464461693721763021528100441939,43885397076223240301458922057851275859,276976398889977335176928719642642744489112833363,1467617225980347369461574469715,66493386497359895109669431812326493011,730647381161082727555597065193555,2920310171571717226041686189654757010771027,21964189588451506756681590316945407806291,725651829161379232090509266901047347594857555] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w145 : Certified 382613444 (27*(2*1545890321^83)/10) :=
  ⟨addBlock w144.bound [2876073380552022889537624946698907464829779,87760425491188949799428393905897015891,5620110304088511801372737141908368427781203,4357741788363914240560544541164699534429267,2834614930546855932377152600143838875683923,168831096447059741097725351081478739,267526339616459503853642208428493395,48252505768598939060199516158664641233684873285203,16679488037884031706702309913562244778835,65153694006826394190284283051068164947,16522341088017093480554683750982951439187,1663634519679010044618595409660243] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w146 : Certified 382613444 (27*(2*1784261681^83)/10) :=
  ⟨addBlock w145.bound [5732879789689271039736284755,43221918933451268068976918520082401875,254504074073085148794332294834096723,21953587648232825913183976704469464058707,87126887472237378871674291797628226131,2576254018378274527404030888275,188490125409556709303884334397729622782923967827,5622832514796177368773583781330833578986835,371530855014575935918365065443446071071030447699,47521753556134520899369038198838242203203833761363,1438748233395254697837709096372790487373122899,4357662972116857235629731763378642117528659] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w147 : Certified 382613444 (27*(2*2059522019^83)/10) :=
  ⟨addBlock w146.bound [185854868002187627884731743094501517210075991379,1318675100308605271090057295628883,11065029303001736890520995319498660055891,503734322613130259698062773117717075,345142949047857516555407603730771,679943268741757236256018206099795,11072638158717291933674338158849930365779,3923657194255613134916245981523,16533058218415240575027164840019335252819,710361311179828059394895552776531,64529974782181258007587805200133196371,984019103976869165500985786435923] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w148 : Certified 382613444 (27*(2*2377145291^83)/10) :=
  ⟨addBlock w147.bound [396002480049415282829104145958995,2656117851562412996229361502291,5622162863296780805409229999424537978145619,679946465761837687348095418960211,1349257163586064231148490973448531,1115562330409030743466912051835736557676203347,22618325686686282057677270760822344275,4082113500394674746093383518547,4269869877253420029181133550064070333762643,168836567238949619557899683789473875,1581907474354454574627752085178298305302212554083208787,136108139945107080205371475] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w149 : Certified 382613444 (27*(2*2743883507^83)/10) :=
  ⟨addBlock w148.bound [4226324370712744094181122387065499898547283,233869507158660053796435,379488518240292319286992768050074504972405843,1081950628429063924017874692166196880512453971,1967712823950153382509264461302355,17192261853122931334647756905308635073363,43273261521525942467464096427354819155,4244776791586669095777464637324069798349907,1570149957392265356765681814105821530491987,185632895186714837823954865458928104174182534227,5622832566002685990009806729990028846238803,16522340601199658765364170421353084685139] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w150 : Certified 382613444 (27*(2*3167417801^83)/10) :=
  ⟨addBlock w149.bound [335187499517725097593075202233010771,185637256064775141720536551944159224156098071891,1083513722133172146825735470858351732552306003,1104411329030382418970067657637163749046422867,8413828476981014816904429773207866520177747,23958566713917706539167765697169263187,2920327230927531750036143233664541381823315,1977495811760056978032391000325024683325404677620831162451,1081936998758866716703274850627144306213850451,4226313814887463550370053673480785875504211,5620118362405351041491732569220632739515475,7101699670131023890347918709815293606956115] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w151 : Certified 382613444 (27*(2*3656304011^83)/10) :=
  ⟨addBlock w150.bound [27408707378373796259215617945188837296979,71637498824814618128303512786183651098437506502227,2963940750696892083584523277898182133091411,11078043257658204000721011601942520990803,2832525378742361034577625719348277821639763,12367255770977701547755917456541979903446541833277011,1093086772317630707296618040271220613696654675,251908096499650954933766220720835155,6379111205553661863992472963411,22048126306681355732443708471768713811,185768054328807620561961392812555986009260756307,16509038911511005792811033208178183179091] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w152 : Certified 382613444 (27*(2*4220411339^83)/10) :=
  ⟨addBlock w151.bound [257262483654867925976746751305386579,22618953807517631867834208721845291603,11072621415341346215663807903316535348051,251908411534707358110518741891091027,174068756866311673407460987049151059,1359873737372706319328067393620307,94335475621850403283039425899232003303191293267539,1004475420445019879657861236459859,188532182439873719938586950604892666387545787731,38287109254041856365959849937836559502419,1633844723433503471460936288635219,24918431184564712446152607571] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w153 : Certified 382613444 (27*(2*1082777429^89)/10) :=
  ⟨addBlock w152.bound [4650625729127156896517227140082903002760543588485238611,171434938077921723378950334763829593,16522466393971658803141488524747808246617,1082633915432265194192867017061538669869730905,21998749559240401660984563360546795883353,3162293499801618302265237520132395160958546237210168921,70963514031058942480425827972776414679977483767129,65828409914208781206547623490497874521,94346893957275078449926967961932626811458371259993,21953555642315243898724499960216125770841,5620313547167660262904110773304987945561,2876113140179697985270369422106804814285913] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w154 : Certified 382613444 (27*(2*1237506251^89)/10) :=
  ⟨addBlock w153.bound [390791334842503314309044899765886321853008729,3843877661309490385368045520985,2876112454960024576223638193854203243072345,65236119707494765427300782582980348505,12174349338365098232164543994192064001560301388762713,5620230470260534866748004537563789069145,725124434691962759908030416880390644983467097,6382205940914991666520776312921,669639893162129140403433712585049,70905777509097626287646633182237629175868730838873,2876235712155752862640953374833589663894617,584377183194717883073601102313097817] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w155 : Certified 382613444 (27*(2*1414418639^89)/10) :=
  ⟨addBlock w154.bound [168836100842738126300713482468395353,27398073764371741563376180030272938118233,22123696990748399341607801338811477593177,12174554861848251417002104602420368415476615424576857,65153815701283873011736393800830749273,12180195690924917361041263463520937789027966851944025,168835625628344541288505520443033945,4269869813869225907171173032251212719393881,1584198502084630494436351633924362255930284603241336409,185637023140144295227671847793443691108899032409,379477626546691828289968637813090265327930457,726010300024343928419898051592004451445312601] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w156 : Certified 382613444 (27*(2*1616737223^89)/10) :=
  ⟨addBlock w155.bound [994160875547914712738050257782873,342813687324347415405081070180174425,368855372190715679711400134021912013917064281,4269869877150343868127125014993533717253465,6179376564642335072529929968251506431597840177422733145,27398083939639699092706784040629554449241,2876089419354189855823868995495947709910105,12352708983599390794068154875269724472028647518571865,6458958232788365712990764730713,136070397471008972326111321,1461223216375014313847361120392763836136230233,3116671264038665918774870183458124450658838918908415833] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w157 : Certified 382613444 (27*(2*1848126983^89)/10) :=
  ⟨addBlock w156.bound [1082633915421920396615023412715513303831088473,65828163729097673093688968921869781593,1024738639165947995687195599243609,16517055450241914775172412191867698220121,251909354636588250552840979995887961,458144277936811521410905,501138335123435500310556712863861337,5620313547168768852602632369516097243737,279836649162690233729764221440599808902070340953,1328975414311185618962832249129305,418061426937749737617815760497216089,185766345591514418639255097133317576314566544473] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w158 : Certified 382613444 (27*(2*2112580499^89)/10) :=
  ⟨addBlock w157.bound [16522330215338897796268718647828294339417,503775050235969647557942955418520409,171428274131730823862593962019064153,11077823132589391214797535505022642359129,4269872595956023803421323532571685619305305,5623513067944686515981066179254725759143257,21954025275050747218850497958144707161,2834596032961709897884731723437519904770905,85756842281491553654292073836382553,108363337408318274801290918201010096985,64540476014930270608273673929209613145,5620112996717617027438878462585984989203545] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w159 : Certified 382613444 (27*(2*2415014429^89)/10) :=
  ⟨addBlock w158.bound [18151890666901745299627857538437475759458136158572121,185633945978664175932297906219347927740554480985,368319545011126131825348897145168365696090705241,85756077847961610081583219262850927449,65163468908575968338922615813991762521,100046806627006228551898709104818911679104355417,725128518049219467874105531590248786475420761,43252672057767097586750319802109856601,43885953338029862114352798247588268633,25230334117252841841745004633,1081951100299809957497771361505350969066982745,97147666872939803988772581828484509981149564249] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w160 : Certified 382613444 (27*(2*2760371399^89)/10) :=
  ⟨addBlock w159.bound [1104415410373061230588002448271221523384962137,16679252255426986598936297129531442137945,4444774981285234301155576694802769317923929,4233800026919160595342263392136757876952153,288438807700109193027036590316885782814977887577,4229716504339169261582138072423411877743705,22123707578303467859858437873003262577497,64488429286539153791111154777272552281,22304472362128747211327856342452602211161,2616907761339533851424514099579481,94289805952764841506607106599786315184920478944857,369192932362256251266918246577277204469189721] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w161 : Certified 382613444 (27*(2*3155439311^89)/10) :=
  ⟨addBlock w160.bound [43222323035748172232820229846236203865,1115563699367772934546104792067775979303668825,1438748230758471966264383923837087224194338137,5620110587843924081364388584048154336758873,5622832534523082131618405186055618121895001,86420731936729628352003950636614879833,1958363895918322026355010059962969,5111460605136089280377778800729,1115561699542344712141323580870300746377530713,736289552381045261678125571793263755454516569,6380970618276258798009827002457,12197722648865111884878395066745109680706690530348633] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w162 : Certified 382613444 (27*(2*3607376501^89)/10) :=
  ⟨addBlock w161.bound [1959947837781738640544305424173657,5790309467694710288893752596242159700825,1318675090382190924663221500840537,369192956319806783830420867493034198519581785,12209661787584580310325273865087516167509528329260889,418264248550680963822403565493357145,5620313547016692158712527083968650873689,1328980416663926735526280211925337,3114449085360912090907798405218262647416460359206506329,2876084193631753340379175008854792406240089,337580825646605619503646897272457817,128966371182032829282679876630132099929] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w163 : Certified 382613444 (27*(2*4123943429^89)/10) :=
  ⟨addBlock w162.bound [340217537070416492061361809582393945,48253505904410728528873471126177408489801174682969,78070258050398818985772889,16538280833524318647914238147478090091609,52313493109982244235576158013155366427837121410131649939313241,5622832515537477873401435438199943111052121,16509038136938748198845186431847152683865,5623515768705978503958262039102269994372185,70905777509108260391965043018132966368278337490265,277154113400454045473744949256123102745793859161,1081940554278190038522784788838806553610619993,171427802591426170475454323405818201] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w164 : Certified 382613444 (27*(2*750716639^97)/10) :=
  ⟨addBlock w163.bound [5620118283530543310385082770016086454635609,5191307661339751625298845436249,1449898595275023475526957450797539875395145049,254507087940931380690009165590366561,1081945836557272743518981294322341051732528225,725661853497447938393508720307586047772920929,1678436128273792546899722830838646857380300293683481953,3923664853334528041206675212385,335674754574022656242547455383112289,312230111288735033919073,43886277063668397247956800532447038049,1309326803552951020574450053613921] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w165 : Certified 382613444 (27*(2*848507813^97)/10) :=
  ⟨addBlock w164.bound [5663674435855567387124901874386368846826849,5664347492211406106712163694868623702559841,1085420791019738947969694295187880520324025441,16522332120656801232509589587272697318241,385856947283994038251766396684385,6500429252736078456825616075105,747608747580307208195489505768407946091891809,86431075334316161238415825896844233569,3883525651334688625010879432801,985443929513989983226682084886881,2834593577023360186562050920286381790399585,2876097306655951967365426186389989829577825] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w166 : Certified 382613444 (27*(2*958962353^97)/10) :=
  ⟨addBlock w165.bound [65859195642479876728810313816217160289,11064738859039162771758548128239975598945,16860047980862300476551117659344598272865,4232438784661229077393771917167944784088417,47523434910024688213234769581195761459452074331745,5111492404507648225674142353505,3162276032509742303343477579272687383682010836830981729,1449898595275063718913327628312253242354109793,47557256298937019459890558898356974897468472233569,5620147393525653589826237190999200828257,43222731499944351031217852556115250017,176665418113654578077752163361032545] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w167 : Certified 382613444 (27*(2*1084030271^97)/10) :=
  ⟨addBlock w166.bound [2656035883490849618214447286625,21977482234597743764780660593119902894945,369203834689395117367232719066698177368362081,85756117462195191684429355498653813601,12165907993113989763771040919864691860299843806760545,16851978639134400379126384966926746061921,11407689528825101589462204112258722761569,179257773494427732494467093253785953,257148396422831648609351128163092577,1439620153788814188284286493663894408528203105,340217720872870129050273547577788769,47578844814083024961703110495668287065762496450145] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w168 : Certified 382613444 (27*(2*1225507553^97)/10) :=
  ⟨addBlock w167.bound [5963251976758347609490274893763292498785,1796257043996981977389444891917619187289624161,1014597405349865745437505407224161,4233807999772281140638848005199152418196577,24378118331942659091403165216239682294163183439457,41131909020990665193752417,254504077767562683198980202261317985,65828042509854283764750054360369138529,726701923893937085659565949489453577203551585,64613044099345029440271061886051355489,93590765755585046459429557574634081,262336899921116938064288014827981409] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w169 : Certified 382613444 (27*(2*1385230109^97)/10) :=
  ⟨addBlock w168.bound [994159027105432166181629486500193,43885520078513665451047969160460307041,252029786549968774291015629373376865,25287794234348296108756556825223432801,5663677094309181483210684991466597683891297,342813684849685633023466058005940833,1438800268032454769611357090800028925889377,174067377957050524403924862246259297,1440820029972996709991613960576204054137697,4269872782300570393721794085585008542682209,64520232561448822879935839307511564897,337581779564769318153423494258952545] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w170 : Certified 382613444 (27*(2*1565989283^97)/10) :=
  ⟨addBlock w169.bound [16509069513309343452441716988064730647393,3162387080920200270638287788217804512037211273280950369,2963868975143518766453570513391564611980385,94346893419666826869007702161416694977973545406305,1451292394360451012494588303655905003972136289,94424191090971896041266616900036942157859720801,994160283811899951652566085601633,1957571000177829153952356773595745,720516098862978096221409323977057,2832575575292685015227003429139360168873313,19978789064714346020911777889,85756199057456543081676818902271593057] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w171 : Certified 382613444 (27*(2*1770505193^97)/10) :=
  ⟨addBlock w170.bound [371174230969799049088057969798793397225583218273,97147755346397062800261377575787461575782501729,95796982260979854193466431582953358368038825561697,4269880597031862355863700716190519450602593,460541777638293628979041,45890271393448633510905948036292348513,5751459404288126703033718475859400585448545,1428023091628333214699037198433,4269872779704421966909744805690617226923105,3162409779867505060874967138969319780195492657860252001,16851979447934515955097838849401296456545,4314143733259247860826191710747347339643745] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w172 : Certified 382613444 (27*(2*2001664391^97)/10) :=
  ⟨addBlock w171.bound [335187499445265217394406884771564129,11064662870924822573984623111211644685153,252036288058730254500172656982559329,984491334982393246331244052941153,254510732124958408145043589433199201,64603196340635110302049632867178711649,11407742324649098417014541542043016432481,85974397704935316477126473520608775009,185634245758270250380158399740035166290024533089,16532965947158328375024574881613041962081,11407769806601055486724660707852723227489,335795972978724420441648601245092705] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w173 : Certified 382613444 (27*(2*2262993653^97)/10) :=
  ⟨addBlock w172.bound [2842725791913743294481530847037900983176289,1318675719017522533839923561695329,16679189706260578667498980769078018640737,168993453706037431072097882152438369,5663730335664738541900205201185292952210529,11234724314159318886243343982135632268129,16852197228168246455345089013552767634273,67158042288062199289115137084511029857,5623515757781669240679812691690129802202209,1482335839077533961896250275112668587952993,23293627728323732672022408065967786593,736284107864065785770842412613109293705923937] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w174 : Certified 382613444 (27*(2*1084898159^101)/10) :=
  ⟨addBlock w173.bound [809564910563645533817018402116086075543234659953730326625,64519949915581113025585707638831385185,2774901297166317286236386035809,12542975370943869505707379197167197294844818487185249,94392565883279503392472366590643721482417121201761,22619004830454283933336176136041859681,18151925278524757168196187622291575044203109060775521,276975876386403443177451823684148565913543315041,12197756200336342209398452336512992884745081029070689,27398073553630607369443879070921751989345,2835239748469430450371258901882541990284645,405931936818651751475013264633100752965865642062217941093] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w175 : Certified 382613444 (27*(2*1220384549^101)/10) :=
  ⟨addBlock w174.bound [277110210396268239838354589823707954993665871461,16679220786954105163704570698529037945701,5232781071021506596389212981349,4229716802316844276477845108013386240691557,168958122312196163773722869516929637,15791305759475889903162165093,335108919374912739065981553824696933,4314106562804512736152688581727903018847333,64488600736270688582087378186302458725,417234459472005272749265867898052104202457167564168695653,11234692480787453648900952454704505883493,337583862297229342799749137822059109] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w176 : Certified 382613444 (27*(2*1372560521^101)/10) :=
  ⟨addBlock w175.bound [5620147434085675845848881939037146909541,16517179850579991136528633997839449787237,725127158259440430178652382751320903716637797,11407461605800530013899072277746792336229,401952596317260477782470680089577893367319909,11234755447658105691558377782575190707045,5232778615059001082326723135589,1318834168387886680002574799800933,107075689146351432540187155050806184549,4229716773982400220051178804639428058221413,103917039542507832712597383908217275701759251727751942312037,2920310256636136897745501300144457320303461] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w177 : Certified 382613444 (27*(2*1544169563^101)/10) :=
  ⟨addBlock w176.bound [168834051290169616402866704688286309,191385616144343266316217249341833748496874409317,16679321925120268526059489266011944455013,1318680690255152903164647442155877,70905824354919281453427608607809048832857198104165,47522008020865989214602359027276852334242252394085,11072638725669916168831491320327080315749,16852165770158914778068039547979341171557,43221706799102573845550758645652195941,188488737060632999819769498024479327187997888101,105751616066575526685871889918327409053294201957,1438750955568517176344246225139061132161387621] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w178 : Certified 382613444 (27*(2*1737111659^101)/10) :=
  ⟨addBlock w177.bound [7013922843705725889317299733713259476618597,32866517487551598503835543696544582929765,2835920310160910270679053367022326021557349,1082461030078933350978570228616788866308967525,33012732566785902634719678471952300969061,16509037773240618961290379058713633426277,669646492844794612282745866357093,5620110275587714610443297722194791458344293,3846907216335338526635456661861,1633686274265811644499964316027237,107065263193677312529586189675375954789,251909835440749811604117106558700133] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w179 : Certified 382613444 (27*(2*1954056239^101)/10) :=
  ⟨addBlock w178.bound [66523812616690670780685389554622860133,65828163570486615078457254593146588005,503734322610609839154590664410073957,1310281288849265922096025588533605,86420690735009009150558433610019572581,5664347014259513849741775457176991857708133,21961562731736578972772338754021050485605,420657731988277789678913482622831205,1201862294513852248228445273200976799179227026988344742245,5790286102363946064992401225585757588325,179256352339261599584931678619109989,47579487833772795671095825861081526585919665016421] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w180 : Certified 382613444 (27*(2*1447774631^103)/10) :=
  ⟨addBlock w179.bound [86420690891570344385225763533051202405,1189601605270691250665898454599250151218663930439595134821,4226316339104566004066157707648799727487845,1348233987532030024255241848933,71636934732266938919168488011233231049029249732453,48252504331262280178924341171958425734194652450149,11234804460029731392269379773907088378725,17022161559023140033917812597255830309477,4269927670050538632290291417680991186783333,64488986637656996653780005263780809319,11747968934513604374215240709156885302119,4229716635960537466073746460413076928924775] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w181 : Certified 382613444 (27*(2*1624619291^103)/10) :=
  ⟨addBlock w180.bound [45225133855806906689830445016348691047,64644564860226412520881886408999111527,18152127444972031573140310433279858673577466651676263,108394491192556368690413482565686856295,690103041406941877126506547448167,4226313712473253458369940902442451858165095,2876092075051625319078294950798012473609319,194242022555558067541562955058951587727655374183,334984674708654038132385475215952743,168833248636027284820181003506616679,994185061926826035966078769105255,18151879039542080065250134483399166901009819876789863] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w182 : Certified 382613444 (27*(2*1823404277^103)/10) :=
  ⟨addBlock w181.bound [58653588919490613355415399,11918110158538351287752815458738325883751,254706900026032428429456841599158887,174185759851540439125597237216873063,379483241205152064279355475407853321049541991,1093087355656626155520795948849356316351728999,368720968270135738496464477886454458280909147495,64519624266358992019725681124125248103,1024742957302584181776644890626407,185770828291900253685792077577487728066496892263,1093086674757194367518996665970850244001729639,379472362804163025640366146811963470124747879] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w183 : Certified 382613444 (27*(2*2046592127^103)/10) :=
  ⟨addBlock w182.bound [43885520000516113868055048689039379047,1329450166478571632086825923053927,11577910868367069704703582604609176276071,47521887317729967536110130047645720979353717771623,984019074811537544377840347711847,254504586580261411933795380445252199,66492696904206167547129260302066584167,24138371743565344983045303604171960486112759975527,64540355247057480622884731830147550055,65154548442325850031503954461589965671,10375516758729218976869058407,47556640720311418063343962703140659997700971105895] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w184 : Certified 382613444 (27*(2*3520227929^101)/10) :=
  ⟨addBlock w183.bound [86420691843584323773475788551632259943,379494130240888927476564927748849465235016807,65859199880256685354460608977308027751,368844491356388522449348878276710006204992871,43335380041259316644138527118250543717,2835922729773320988633432261634209908591461,47569833962782386810097596038827148599408798535013,11235015042059492743038042265917051308901,16509111845750537717870758438331819690853,252032955686140783324057109840202341,725133732605856439630191468760685642938649701,1004456851297211978156624084928869] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w185 : Certified 382613444 (27*(2*1146864749^107)/10) :=
  ⟨addBlock w184.bound [984015982454851979225492445530469,368333219532498995817921753222830276420767077,185632018446856748670150627289362028687203437925,279830714614691111868559684479604733981125184869,6133312476466676403875008002340123642987,17030095378942738083408481147854900759403,72412950898394484583529362450992817136323818622571,340339393638731555368812841470331243,2920453644510057751956396225110683143048299,8960216072681254819833180129643,11104615729970227314791602161440086494059,5151157100097947460202565404779] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w186 : Certified 382613444 (27*(2*1281720551^107)/10) :=
  ⟨addBlock w185.bound [3114385732398668463914025641338594635256232940742709099,185768137339098391519290634629533634340242787691,680413143167874632639681566935659,185769434495336288429790684061190596555581623403,1093086687902840505666028232357770528616549739,27280987680360272528109691161945770603,262333562435177627295017983482595691,1004463756259039098603520867633515,727044758453426662778344364577305341049769067,727040883029432770653841751214597775704132715,1633531551303269738242333301606763,501584387200063869937679822065437291] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w187 : Certified 382613444 (27*(2*1432291517^107)/10) :=
  ⟨addBlock w186.bound [67157271556494480887162409933293161067,4226313743585994423824847136615099407863147,107688460829309781216863439072399264619,368332868626733103418913586311525898384116843,1082807433324716430817377474937456755255479659,725656414297339264775541586083005218649082987,11064584826577970374399503041556701973099,736275614776466309143456569988621520518450795,1004456236669605466332675657369963,254504709754700267487758656596019819,168831817882426207602019440655796587,43885683565190986893443628986375801707] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w188 : Certified 382613444 (27*(2*1600619561^107)/10) :=
  ⟨addBlock w187.bound [3846921780113571698673956489579,11747969056207455110611320986348376754795,65236119717398143681106611265390185323,11407604180607735709436694252738851310443,65153047546491069479346860543113104235,1438802272300571354872857023738336761941099,252517831485231090287243044414360171,16533214637625754413316789635047618579563,337621867072727601535144247553886827,85959431248851764183303440900753771,45889868322591634776401318899878529643,11407461343079949650476153301179737115243] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w189 : Certified 382613444 (27*(2*1788834611^107)/10) :=
  ⟨addBlock w188.bound [71271153727489661062547959055828718961363246058859,65153085909811619416238867525212638059,86420813059995856615830247226073090923,24146970176685453889506702060799766258417809393389419,87095690437470849054989930048099650411,6458967932973140280923105593707,1104415371270015410922722777443355910144986219,277377106064119115395650308491466309665772997995,408110174086138830134597885467776243468838480963010319683691,277466318388716201378672628746759116286922133099,2695673691928177906258714626155,64488429920354716087940466665004010347] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w190 : Certified 382613444 (27*(2*1999286831^107)/10) :=
  ⟨addBlock w189.bound [1461223192304308292340436970022840172856282475,12180448971013236905932065669806658687751550600023659,12729773550229413723817569781614132333988020056690027,6227267048656381974095088771191794316916672971883745131,2615783486744629785222196431211,65828897957832949606921541436279556971,369192945816865128774444797480726488635083883,1318676986439524444950283475814507,6379111090885674707275834132843,11407603531420780046249000249470088972907,5192555320009186130751042947435,726692497678262516220025773256553404729462123] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w191 : Certified 382613444 (27*(2*1505180933^109)/10) :=
  ⟨addBlock w190.bound [181852961594341522002829127908919659,23293630891853043626232055609506204267,1104410930565793895635505999774075345521806699,4229719211184329728091084879081162798336875,5707903105908590775990944933894646909308011,16681837451989915286876535609145235802987,16509069806928809671992817075091967249515,186122482389087782795090564293960001750177353325,251908086986251508756213485405669997,27406059388744402426633480656067534195821,2920328699674741029217431460587693907970925,171428314355337367520249810361977453] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w192 : Certified 382613444 (27*(2*1678709069^109)/10) :=
  ⟨addBlock w191.bound [17022120345143369355422069995717487299181,44561276447562006756564994615485991789,43221064893822257175787314324310526573,6133317790466526958787838787301084826221,16679179846749337567500987487128699865965,47522733133452199470151448425183886013655444950637,85756079269116775811799517629784591213,107023768576294205757274667946900654957,1440841391084346345441103479341558629010285,65153043918256854918484171355931347821,11078445883710367770936390648430052313965,254507885198428835594009566704503149] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w193 : Certified 382613444 (27*(2*1872344489^109)/10) :=
  ⟨addBlock w192.bound [259744254433025022389544859621329517,85757911228240561315856225902725741,43272747879322954246804290765803162221,171430179443472475157741391433369965,16509381030363057544954314120176306424685,1796431268705004284301088375564472719540161901,665205596181985770078611125766253,64489288431936375114870774898562108269,994173284599788667327374248184173,337580825011605467302375966730685037,89089572352418168208681183737440439149,5707905764982403554471173205341463878503789] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w194 : Certified 382613444 (27*(2*2088239519^109)/10) :=
  ⟨addBlock w193.bound [188491518525556256658845116483273557131876044141,1438800268032957969862651999153708514872173,168832139589176392709510680325720685,85787474808135639340805054912090409581,24918403179823579372742314093,5623513079205659151059696156482330325355629,18163571055428320117070508280149917714060156606025581,47523078098101522421201442643231339792388036431469,1082830640635600974995826099988029380160982125,503734322610599071263242419131976301,282731401451467531791123841978350155937159646829,169038930047533931191234165780187757] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w195 : Certified 382613444 (27*(2*1085457179^113)/10) :=
  ⟨addBlock w194.bound [174066215385149804158744131411053165,16509536791505021934078479431244318575469,1081936357172684966037951041564499330590248045,27419382862409096909790008204287108254571,43221024181686929052469044353503267435,107023724827505972509060493956644932459,368722545516804908508622958263501471578451545707,1318837306521782390610667504208235,70906044849446900418277808610157078780520080018795,736283653947386093098691232304867644883405931,70951453029835681208365607731971844502677110853233,659499271676852234995685277894769] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w196 : Certified 382613444 (27*(2*1205804651^113)/10) :=
  ⟨addBlock w195.bound [334984836924513868787208383479745137,1798521963505923070179848393179706344394263921,186126245740616370798852423557762842367560584561,335349760085687639564786061812370033,64540596109493055882248899233095420785,65153044710876969802075662744965811057,374073137266214907707389464290322899235206532465,1082810161760563104529623151496810278163778673,70962868277382865387415368950430872929062212537969,725651820485050720535339797296125224507870321,1633844723733961932117473778403697,85797615123126290375187959623658965873] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w197 : Certified 382613444 (27*(2*1339362083^113)/10) :=
  ⟨addBlock w196.bound [1438748225254311828178171835057177990336941425,4229035940214274998088933413883063067807089,48252550370086677665454229398355378916287324556913,736274785992635308738426563309560315129433457,1083506398746214161783466974650559980830133361,16509038369986217819320853734453262355313,1308534586812600077952587635951985,21985494225220816455148970013458500209,5113339275382463052996775315825,661247916978626531764964805773681,6458958223421022473462822930801,168832619757585249517863694994573937] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w198 : Certified 382613444 (27*(2*1487970089^113)/10) :=
  ⟨addBlock w197.bound [65154426708873116885721617840606874481,4269901856688538461873658896985735506496625,1461223208316410503715539679211675261121793393,22618304611970271579752473662676863601,2876092075173304936564907109788409612143473,2876111146344037454395040987711141435214705,335187657932179245133610573647383153,4228366057079101174974556641896055505095793,24870160228293980355254148926231376115992730471793,1653810858803050375893957594122865,16519744779824233799509879811175700171889,282729825961394442656918883275054927129774591345] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w199 : Certified 382613444 (27*(2*1652971373^113)/10) :=
  ⟨addBlock w198.bound [420657577245654476778102053022009969,659985218771205975619804218591601,82235382685771128729962353,43221360096765087896931872720875620977,10529891214486498481118578545,43272992577976284566961720324824697457,97144879279942894260809279082581860715424976241,251908431961293842620634085840325233,129630985180549177659156336077500255089,43220908543485858543358472967420971889,16679190598686591478553748451501651069553,2876765077245638369966068440712662960508273] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w200 : Certified 382613444 (27*(2*1836469673^113)/10) :=
  ⟨addBlock w199.bound [11064831742096262912869657940973834406769,1309961939338992565206772933790321,16851979734423514115958572392063261805425,12352687148686861423326299802704826398992960665882481,374073137946811078967082314195451471139623865713,277198878566822788239893570842710205673423703153,11747753758691175737607970336437995768689,276976916289471619683606934691097963572459801713,4314117296618780827312229992540216580967537,279831237509322110704599878788447806162355818097,188487380737323999837364210813927135647658609777,40529438324629419044308849] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w201 : Certified 382613444 (27*(2*4461380369^109)/10) :=
  ⟨addBlock w200.bound [48253516707017417316903615195389568970479481720177,418264250405013486871138229711080305,168954304626007801695204398740736369,128405603123182576960093096554588605297,2840039907067576350431455996244977517792113,4269888649959770729104050355148615973014641,4403260726004689159753396921485778193681521,1093261613692866817488088713598160780226661489,2876089416595935841075395008340326191402097,79817530890608014672856945,6458958375013771186827298670961,23959246174634611641203415168592710509] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w202 : Certified 382613444 (27*(2*2239564169^113)/10) :=
  ⟨addBlock w201.bound [43885399691306124742731007190160968301,47922004807777206886265839695073122820871693471341,97146408508829993455141251656280025547905633645,4357662705413403230512182719037558858386541,65153411327553460181413583737507351405,11234693129956446529986579276065371917165,1818035123486564222337796734397718394248302193,85808041384667746613340477337828526961,17022504564972109071328466934522347719281,18338997130952686975558346426346553061790580241534577,171427347341182162816426601591147121,72378964466277102584764179993419740861764802514545] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w203 : Certified 382613444 (27*(2*2468401151^113)/10) :=
  ⟨addBlock w202.bound [94324102759018111782347402538337712264126430252657,368319544983726641460676496303761119045682138481,4269869845037109668879937608021549920488561,1082473322747727060792150757413531663507328113,2838642569055714196750865810007794484055153,5669110916050765390632090630308722288954737,117730920162816725392444228419346741470018394197873,88424924631162806401866746792865499505,758749777030509167141395115623956291920137585,1570127993978882620681752253474797944638321,371308021107418647000447763440512435111799754353,94461073239869189139964443519441622687997860449905] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w204 : Certified 382613444 (27*(2*2720697029^113)/10) :=
  ⟨addBlock w203.bound [174064535646719548693694471554402929,16851978719035400360136407237112353065841,254505994118086082869083631594310257,11064579958600983442191161430891678731121,11577695946052138407947969910059586751601,11064673255361263825478454248685042993777,1318680712321128776107237445405041,3925514255439923244434603051377,65828532915931075156020670243387542385,17022120335478706052748395152149373454961,2834596676845524310496887801968296258112625,1093087369806547882688537621760863271496649841] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w205 : Certified 382613444 (27*(2*2998684019^113)/10) :=
  ⟨addBlock w204.bound [18151879039541399331766668054353220401449267564187505,257145078433975012784833358682983025,1482335942924043925872654559375416953474161,11077876343646911847761393438888811105393,1329452006536900209035233203652977,185634236227736349234217981448634111433468743025,1655078494764492485767238451661169,27568214818046574724710844284785234479985,1796431951802625724380439213948852226425556337,335350394416108179731180381813410417,68486497387589992717684187393259670129,334985155686666883625656842539829873] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w206 : Certified 382613444 (27*(2*3305267921^113)/10) :=
  ⟨addBlock w205.bound [186837125640648537061852715979058630107769146737,168831357063599914135648684754406001,168837854087227795746363078188403313,252110752814786444361823894899198577,11237320432164979014159734913282641562481,86420812922766422420335927646260497009,10994194840052108652297783409,276976752786297266511095482612355782271794613873,107771415601737943546193059209575336817,6190600930755963391636667117010945930556379020916494193,335471458143893908141331009805552241,17030096282055815367420520645682321754993] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w207 : Certified 382613444 (27*(2*3642916103^113)/10) :=
  ⟨addBlock w206.bound [65153531747549564976921456613378558833,725995556865899870650646320714249496607264113,48995640905053586138275060375996204273430596750961,11234661682078508614353251100532531071857,11064662791847289341762477990488624532081,16509080516674905575999273883990938815601,1438780340039597651881189194035674940771441,185637768192530145391534544756941220355513585009,1081936342203435073731496680500128452115631473,5664346953474866310897789432305581457608049,176660674172646307631136135114983793,11072506220609984732791276722653344631665] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w208 : Certified 382613444 (27*(2*4015199759^113)/10) :=
  ⟨addBlock w207.bound [70906401648405018114856436567088379512174890389105,1093088750208896208897010088709405499902856561,94293345725444616942504561247325662472078822769,65153047087525999247660704727673146225,185635636832513015444222269648516628493363514737,16522372241764208529027267525162983951217,11234970004889741918868237880790616575089,171429504015627951342335108762765681,185632841896870960616866707281791451591938084209,87095692191211797091640647460702325617,64540352250472622805754151268839393905,252114565657379666266403156684638833] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w209 : Certified 382613444 (27*(2*4425575849^113)/10) :=
  ⟨addBlock w208.bound [4226330290149179854762631064480448021990257,2835983946910646818186105408335534228442225,3923707852138043533054706649201,2834561675555906594845148308662420562709361,185769436537020429243316254208628332107073260913,21953682368361896711953253190752672746353,4226313895246375944268607617154549854571633,254504237465463894383093647778581105,94335475440230686715003461931870990590510434291569,67157311060562159615493948151648684657,728797906424895255039926631347057494290009201,1526593118698228345452686952932847728397425] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w210 : Certified 382613444 (27*(2*4877831333^113)/10) :=
  ⟨addBlock w209.bound [171431130174251773039773799343262065,43314810046837707408969905892932782705,199950007979414035959368091902150243388305640305,334985158160093633013305672127416945,100044063328411217509669213086184774377715469681,725130559089184151350389459000831942345952625,690087714036439183486860299929713,65828084966267755972547832117540096881,24940192182973457752643143793,2920310339712887235825019894946082927873393,2838700657897259990458557643546212963650673,48252636741979286264793776502349774458309030120817] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w211 : Certified 382613444 (27*(2*5376352439^113)/10) :=
  ⟨addBlock w210.bound [24199572767840188264882647723375167100796402060693361,11064530518468620047199457422115201682289,65236119712298990678758014132417661809,3007480711849480592311005255256322037845105,1014597410336832173829526225750641,1082808190818520531277229593403311176015613297,65828085768595430503601174976561744753,12165604223774602011560018623138488535452141700321137,277644723939577589554033106222067608053503954545,3963271170735253625343410767985,16509069290757715210462983921431111732081,5660270867637594933392026401708267867249] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w212 : Certified 382613444 (27*(2*5925813749^113)/10) :=
  ⟨addBlock w211.bound [736275508427842061773806278863210659364408689,737668583242500231824502677461530694806998129,3883489736649860665782524250481,3114385641054821232451850953331215080141586669734006897,1438748238479794719336612399602389381836115057,70906390671594882040246261686341753686635233611121,334984835691333974929336499299748465,43222028940808919247630124364163517041,1960581665517706975984765019949681,2832517333400083732379262549448133301308273,27411365838326617433517128162358577400689,188487918520239816017106197108604330140255849585] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w213 : Certified 382613444 (27*(2*6531341393^113)/10) :=
  ⟨addBlock w212.bound [12165728115337262431847172616926999257776375800335729,12197972495351755066398851414080764003755737618386545,48253863587456763741524678389472433638356221496945,176661144744434326060571287205251441,70997257370085098855357496555360782300391811779953,176664477279076174022596331505388145,47556317707308313905376422557874131351940189588593,690112347151217280809151887116657,71648216119024697923463947182524433427050711027313,71636536510876097160042173125603548201940563070577,5663666398534021152080926676571272416267377,2963901040051073554899300718076740719021169] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w214 : Certified 382613444 (27*(2*7198870079^113)/10) :=
  ⟨addBlock w213.bound [1081946006708839530055004273997348850831002737,405119333157372546673902525578021508642380184897505569608049,4269869854443719629769748657186068484787057,4314106563431841326921199902913249588088177,1004459991668612189327036307540337,279874791589326143695505208611412658205032123761,11064748341625215876144363987707368770417,335146945180988414827459182717635185,259736938865057932115087793281370737,758772936844837735406080911338880234422734193,65153571044116536884882405048282974833,1082822401275677574451960571947801965986909553] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w215 : Certified 382613444 (27*(2*7934522969^113)/10) :=
  ⟨addBlock w214.bound [95762723145765675020656829296842423039607824125553,335188453896960021772218547323996785,1104413326914602179901616882157943325979249521,3114402283421564669906249468349666720798993789090991985,418061424527113495715103233814497905,279830720050901198342406526847699156710784175473,1082462893108907759674892995850540599484550001,65153166405138745988863080899287517809,5620479700504965834893430636992732662641,7017310048728859714762621538911566042172529,342813692914458035640009916376615537,22296569441650435145377917686805172915057] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w216 : Certified 382613444 (27*(2*8745413153^113)/10) :=
  ⟨addBlock w215.bound [188486339623398516395080262923250957921391283313,48253471930622268861967168297097845972140803952497,24325262223279637183743359390600693063114912680054641,4042516683224536726390758115441,71636505923572112385285228368972463888454759157105,5230921715037301783193872435569,1806710529286467675567357725744072316812201585,185769479412597902792917526457677815043375304049,12180195367221107356571728682281501726902958283886449,95020558119628988641266784083747485637492975275633,3114449096465102949773334128519435164426311897922736241,1126712710836354885437185556168249125640670321] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w217 : Certified 382613444 (27*(2*9639157181^113)/10) :=
  ⟨addBlock w216.bound [725124434702351065277538131269347297521372529,32842591383628705313305288784071025429617,345133826493774222227496446658929,725128288535686102399446488191942935419227249,87791457095739341807452749793047153265,4226316361172930639870180410735878927617393,425890437044652540400585409620413041,5710625354117339371922058538114405983128689,21964189713958507619364543674451199724401,16852020299242726340783511227413374897265,1189604596624880041982244959198652474965343588791980724337,279874793436342986473125237161847982942768926065] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w218 : Certified 382613444 (27*(2*10624335551^113)/10) :=
  ⟨addBlock w217.bound [22636778876536275517898176280651448781937,191389106088231396331621270158879348092555299953,423294445200363968851521246329506417,368542554470409387132317362819031236403603508849,1584175049555723556685059988647734422682196287785864817,4314106520594759075774366093395640496360305,16679179447162404216675284516621772065905,1309801618755895800036947465931377,1308564909638225610957179127921,43895781630277067559093009517730007665,5838571524065912419493519877831068593359729,16522330055621114276615180482298251512945] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w219 : Certified 382613444 (27*(2*11710173593^113)/10) :=
  ⟨addBlock w218.bound [27568214739769150160617677886952426376049,251908084100152430900078153007827569,1093088732264396575719906687792129965179342193,5623513598760338924483422049485868568480881,4653615961477135923888531370150778950683355237887447153,6240889727609023325244712856851226338670287798209649,3162339547863222115575896186170653329933247690864005233,33012732689738726306563290066144542919793,335481922337549669772470859794801,24138360587758882687756373663569887850356357271153,78024794574161514447613074680142600636717398576987182240960881,87116621398899792423540763618482653809] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w220 : Certified 382613444 (27*(2*12906732869^113)/10) :=
  ⟨addBlock w219.bound [11065019598645514837069682453259728784241,94290558200702357897959853242700736024915938673,21966847921802527987591710918590746790769,186042682087998049085260511841271269898165095537,252111387241508640512250457824627313,4226313814846896836162084361812170129083249,11407691881583479149594053302765528746865,43885668774048256270427353817069193841,11747885857794208691871108401733917936241,87095689473953386470883746858080340849,71647949903876200140413179989725446251328498372465,736295946637505242121108596696092886191246705] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w221 : Certified 382613444 (27*(2*14225794211^113)/10) :=
  ⟨addBlock w220.bound [1806710534322377807137413828908399675790134385,371175100510207246210491070016906967230587932273,1584175163732750699745603918268417754443912242537500529,47521888710845825462178860816889079907071806344817,5663677166423527744573856231180079715126385,277198714890851106720192434530348883007980768881,117673874485614826738654622703196221665174000045937,264933048350393796179008511448255089,334985311024116843797014133637581425,1004773736928261902262312425687409,12165569992827620555195914483953574252929937340174193,4226313895571046779134534276713700617292913] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w222 : Certified 382613444 (27*(2*15679655711^113)/10) :=
  ⟨addBlock w221.bound [47523077923876940469440514899632066486053925490289,30182065828190979330501970033,188491518525566803680196441998492246260608339569,390802237031168618003256438398829370504711537,1581979862673993905081696556931935899741651240537624433,21977483128291416783359456176319293623409,769900192165029596449171454825718585447615857,1438749001686480677974223098662287667584765297,1083504363264574425875001903769928601319181425,12352688207972197826967002282978127057461910327201905,2832574910719733696124646375796672256085105,47624516740930038162581797909315657418322976640625] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w223 : Certified 382613444 (27*(2*17281983443^113)/10) :=
  ⟨addBlock w222.bound [73109448463968517799343000002547566907843180040049,21985818743757389834544944778677259121,18528946704987807773854969101788118180128885758430833,2963923904310647736418226172112117204847729,1440841297620933208837627891064120934075249,5707903095513698657492483024185254325587057,747601466728441274024008192948305727281630577,108363337247362973418647773516516231793,4646897880997580293122024073548074143180653477166649201,16509180538826399969245238434728289962865,1115561699542345030290694974699559543591210353,797292970693317425826372464996994824933784334973071200113] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w224 : Certified 382613444 (27*(2*19048148393^113)/10) :=
  ⟨addBlock w223.bound [1189617815464678282709639199050143430858080060424019710321,1449907525029388593377058680170441312291982449,334984843120645800396811734799813233,277109680193681916788049465158693223301194124657,371174075121139613143286655836155438135198944881,172166281045042585017524972674591689841,94290426809848470816612692693018034049040452721,2832517413961816638413097893920070705679473,6179417408991001138116436033615198488238412561846129,16679366652535397749030759135712404769905,2965230112440212648501500595932097079479409,5707905795172782703260733614407728160509041] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w225 : Certified 382613444 (27*(2*20994844583^113)/10) :=
  ⟨addBlock w224.bound [24195430639297133256361783387804035046916661382513,6211750278383734451194113679973316359268200276627057,1795560180488691797345539864494456610348535153,279830372114765690260899668799745634094505725553,130378675928173357124874668268470733681,368338313146430949877756259688666346177498225,43886657081237881838864479190276049777,4315475666958650619916639734056046371736689,1629868110356197996176894253708410986400090468097003377,1014626022890788689741130177644913,185632885431759421562037306249345355924797853041,16517138312521955652784487740358722915185] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w226 : Certified 382613444 (27*(2*23140479071^113)/10) :=
  ⟨addBlock w225.bound [24152804765297475240506499104634358964934060821778289,3116672086128115624608448682745336829185040720983822193,2832559692041063117598753687407319640902513,736284448156733634884711462332961832840924273,2283515653508288903065290216245873,7057465714710859297420058232302059731488113,16679522234581324698642344170278365236081,21977481869556460756502015514839135488881,47556275066826436659340029029697892849092704538225,4269872668648325919799451272831216744860785,1461223883595981850721850747235197886890052721,24170343383100939369777110781439596299581985131007857] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w227 : Certified 382613444 (27*(2*25505445863^113)/10) :=
  ⟨addBlock w226.bound [188487380733881486688228396278808301175617031281,4229719651174509350078032184700590486916465,20433316465432779604164151409,12165907993114670359660085439247320785586763903471217,285584486536610164591106703438776444200765820785,277467376872912542614086693621046774501466901617,47522022558873367281012917770182980945321392541297,95020601328003542522417915431819353046113453543281,4232438783677378140656732694869298645765233,45225741140291766559149857541017111153,669640588908234469695782968298097,85787393408073787610452812044962564977] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w228 : Certified 382613444 (27*(2*28111886039^113)/10) :=
  ⟨addBlock w227.bound [725667295356779215952102307234880132199681393,23293953035513363983574722639105034865,194240144388228780577683745915874766951677759345,88425284937774162350292359975815809649,1439275684273347624177028115967044150081424497,185766345591680447803488868680457188871263423857,16851979977772815240746005989474311146609,279874815371193249783085340334811766212109471345,21961562288575993948691860391811280079985,4161341640238987275497219229809,11239533251601870417898239347860292779314545,729838139007520200876284691297270677134839153] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w229 : Certified 382613444 (27*(2*2160973259^127)/10) :=
  ⟨addBlock w228.bound [105752966287152124035300568914109546598519213169,277467533402136595338531077172756424523102621297,24138201433033738722158216770871374113777293653118577,4229716504307477953208690266386518629223537,186034257244936471098700362850176983252677364849,24152804763859439279486781494215770268222080311037809,282732958583578602896397728261993571108000959857,11072589297828882393299224228845826542449,87760303984295568904382923912154778225,67821924424634275395252010980328802929,67157393155941274417066405376490802033,168994413721284340084487927338699391] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w230 : Certified 382613444 (27*(2*2356410911^127)/10) :=
  ⟨addBlock w229.bound [368319723334886533850718072970559314143499062911,12174585614833977805694501443229072891849691263864447,1570149261623377285655340726743513301191551,418061584779902255298754018770619007,43886287679620702429040073351142902655,168833353743873765841035098149030527,4698513017567198275187036889623203485002482726834868095,1438750312152192908254453747703084063382113407,86420815278713168722765741705802877567,43220785613564087865281670476205853311,7807693905773528789096224590207,277510911237806663163399820618771577815545613951] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w231 : Certified 382613444 (27*(2*2569552379^127)/10) :=
  ⟨addBlock w230.bound [19973935876084550107640694911,85756077839160631358994059258442877823,1308534536275242764059635121719935,21953557753268237930895687648366915423103,726014591401021394449593630857498358356708479,337581301015580370021719444886850175,27748989744507247630859235478757480139903,43252061289100215310718634045335079551,5230929156486537296971324786815,16679179118920874175559022284783130446719,94424189748038797047738863297784160001419054207,64488661994686021862854388363715349119] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w232 : Certified 382613444 (27*(2*2801858819^127)/10) :=
  ⟨addBlock w231.bound [47579119880995229808706755743119973067191168208255,277110542164423659663870927238896348733257878911,4226345716359383994235477096817285038279807,85756123948853647915916270970309380735,423415980580149073922804549272144767,2963898137560737281217485011056536826874751,8451259537177211518627644674149931285548415,758750458290972378195443342667028942213680255,5196878362956622469949810477183,1093086687268407053324938469423548037200022911,16562238169706351115795772863088578333567,107023846829584589413587692743320865663] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w233 : Certified 382613444 (27*(2*3055249259^127)/10) :=
  ⟨addBlock w232.bound [5620112977406229057179156317936012682398847,16679243879350608622955774548953396873855,1104411348210727013089797823402581824991202687,736448989297564860355504164646220633010277503,27570873314771323543005516795814743051135,3114402318010020453909690484744662337686305146332319615,65153206009316520870675974863469611647,194243716992881516228467802157935401423908572543,16509037774508334770021307223725460884351,3883424463500244485115559741567,257141439715960605373768239686158975,2576193136069110936822397077631] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w234 : Certified 382613444 (27*(2*3331563401^127)/10) :=
  ⟨addBlock w233.bound [418264409502607550871650694146886527,2920384524777017314878309199715916160371583,16519672247520316744440866554210648263551,12180251790483498697809157206108432235040111902133887,24930501512538229126317017215,1629869606111769962878470959053225946772683932609875583,727040926260494158997922811694767800832822655,6379111100253306196920537909631,27751648281936433495417123761900984011647,7022073606612655647054869476210350233554047,1318675213750280797027792950331519,27741014335814059620495321055297961135231] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w235 : Certified 382613444 (27*(2*3632861399^127)/10) :=
  ⟨addBlock w234.bound [1449899278367046714733665687932415903500013183,1440316254456515930951172596813464229280550015,61080628334305237182252927,368319548888745034566518834449878152006823775615,65153043741104773081798945313744030335,390802223738157183048843940113349624387013759,280053204829087624409030995205471035467854187903,1653968674141279911848940495637119,277733918029882349644861892024958257017862950527,252354158462138815587749656649992831,108363338202468157866670405488287878015,727059302951766423717234524480543524535864447] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w236 : Certified 382613444 (27*(2*3961547897^127)/10) :=
  ⟨addBlock w235.bound [252032475201069304057427094972336511,2838642652173027521743926285626741297712255,16851989536144031293580461555409080093567,4226441418016813899436343391829574013750143,188486524715668193672622887482177028579304344703,1442159891916938584298150123323687507528831,17192262953166041813759493313107111775359,25073145205124538264601299071,129630985181787023536748328240151858047,2876089499713090102947514200010809118493823,66492702133264868220630637412960504447,16852043518812701049847100593148004207487] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w237 : Certified 382613444 (27*(2*2194001279^131)/10) :=
  ⟨addBlock w236.bound [368321979611963100700882331076388248112139391,2876111167112427655150442534606037262863487,24172592574630511798337372658878226644805076979071,16851979182124319747516417508692105431935,70906390498019131964706100021533833026888153894783,48253839892914990344567584387516194533538372849535,27741014376049195703976168261861223107711,11235170496587935464919805445261509593983,43886901740279604707450736245381860227,185855031505228420709872963289343015169309478275,725139187757182611918653866299794805360364675,43272750454857158102750289366004992899] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w238 : Certified 382613444 (27*(2*2386126829^131)/10) :=
  ⟨addBlock w237.bound [3114403755961378039169188549606174328390038717285207683,86420690726924318292985020310878620291,4694792217129639989109449507441123350110835147099148163,5644153978188110221927711330351949220739,3883467632376960066448076245123,334985179821598208743960135529073283,2615787874434105645794775336835,4228374201195416207549630324399726917127043,1318676957094582108750775257991555,503734323232024639221310878931683971,43885953021117074980536240889759730051,11235066985472070221957471735839078419331] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w239 : Certified 382613444 (27*(2*2595053789^131)/10) :=
  ⟨addBlock w238.bound [47521799511273213761271440039972369429451485023875,257141264546840510467676412655503747,984491353711113819460823139420547,335187661645980473934209336433511043,5623513068497820802708419225701375733206147,1328986591856976429623333156096387,736280910410500391579132738642739563131899011,4269870121938191398925518130742652862139523,5111460501024898840850488822147,3114385823742516387241389839569135456573656271964016259,1438748222758956277601085742241675486491905155,6366578152346260212369565711567988243467971370225283] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w240 : Certified 382613444 (27*(2*2822247371^131)/10) :=
  ⟨addBlock w239.bound [16509038060880314837983342753175798746243,21953597547317509008552821904346485296003,1570127329361615020312795513536744189791363,81649849038514717849749379,2876109796348290245785426639753679209303171,21953557834396024242812520835008137988995,11064738859039158155239482722122653699203,171432084469858214191141691381058179,3843848712981585977362564450435,100045375399392062936430368767301885212339015043,24869112093351485002715976319399158060467708694147,276975702515405347739133806364476261475881389443] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w241 : Certified 382613444 (27*(2*3069357479^131)/10) :=
  ⟨addBlock w240.bound [24622206699964647970361043103792302723,18151913514042440168364257206601966409126156124097923,1082820411426559533569545567627673313982876803,3963288181576105931028544948611,16509069212363230493862282912236115004291,2832517489047288847802499648091494721981571,186038529791086423499711217030528688847379565955,4314109189425996057864679673516614891146115,1584198376623953888869373052539701069667440224162877059,6379113518553719558904833051011,984017837022609483727679718885763,4232447226362220408764553849796420494625923] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w242 : Certified 382613444 (27*(2*3338151821^131)/10) :=
  ⟨addBlock w241.bound [174068328697419026797339311376632451,24138189699235636524136683352791209952269639689113475,85758030808036470182325727969216899,5664346983701123678087857605241331927288963,67157392190843704753163246381512199043,16509038502100149971302119161571115207555,107065304078522623255921571096314710915,5707919389569360349858940796477737524071555,679949457809223135977614415825283,21953588866446198646809235895400992148611,1482335143310744681119676701777935752694659,279830229551745497060646361747065760178848861315] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w243 : Certified 382613444 (27*(2*3630425807^131)/10) :=
  ⟨addBlock w242.bound [65828331207529717636242153059145550467,277110717021459145784878027968965285321385249923,1585695012223533022303089474482676676314146724991275139,1349257163728306918619754364209539,43252188254471468523596127242843261571,47523434910024688091223399460229453822687679024771,94392565354000225541282307981736251449383381175683,16519682103497544255610117656871608454275,726010302641137152266887500565232747689217411,374429949153154376595330902406163128990612131203,4269885905833908997095288188789006738590851,984491450566680183207672004413827] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w244 : Certified 382613444 (27*(2*3948301157^131)/10) :=
  ⟨addBlock w243.bound [47578847601676042645584679501204011342903053717123,420657573560772875617211439953676931,725656406321961307319959068938620857925831811,48996189588309676775155413569483904003227898941059,16509081016525692364005727389434466208643,1796431268569680364340678742840682572815339139,5620147395680770901796222684132036774531,5627596488388355961558194178464188215266435,1584174994205273973911013872863728050227135407057211267,2283515653479621954020711395953283,337580826873270654434774514198186627,994160944681054097876198579702147] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w245 : Certified 382613444 (27*(2*4293994847^131)/10) :=
  ⟨addBlock w244.bound [1653968674141646794773450934389123,254505989804119257809877245460548227,337582260487549582308847995737934467,1439271613361892749609154406812684708783525251,171427813425635326571731859394202243,1081936982810767626153348128235426832363359363,11407613997131755526101354297181241543555,4314114555087027663068988467746384139193219,459663397990226817700620032680295196040102350467,282731559182979602331535109714868076930346061187,368542553164943816393596553918044005057536659075,47556652566898998516797723320641460915092341853827] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w246 : Certified 382613444 (27*(2*4669955567^131)/10) :=
  ⟨addBlock w245.bound [18151890689382034487919467300802001348628058619710851,64488435456739386447075019580846312067,725656775846747468551471218718386999571188867,11234692815577869831961685757189456595587,4226321787862281422055278522235350813838467,334984849891235590903743402649127299,11064593799089711624311611596219537886339,11064811236679254960353436531848525843331,16509038908975704880298810383131242204035,119146749353306491296844735472503242083308472045187,11064662789624568054712423875053473696387,24172235768151292421974900186735516685011175804035] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w247 : Certified 382613444 (27*(2*5078877929^131)/10) :=
  ⟨addBlock w246.bound [279830742058185528675143526355202179850899885443,109027951250849333658409401221547756419,736277528854398353581825432984325519609105795,1309012990267048305006024013842819,45225567511493048224511447844904045187,64605135961638073717042045770493659779,2835922721944575642754158150331861851507587,747599404514281931932220791354964518761729155,47556975056578864547913176587562050018893760237187,16679180337053128134621727460977868082051,22126365836077472483365083008178812554115,90992040556734418654263833532369539] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w248 : Certified 382613444 (27*(2*5523513509^131)/10) :=
  ⟨addBlock w247.bound [1093087410347068847539837037929041014441708931,2835928121930986537282363996679906576764035,726003787435262469294776068626479358666804611,18338951460071854533589935124932942177847517632204419,259736966679985411698242193031760259,368844483383413713534252574203562531798715523,43220826138774068726790214206584720003,108363377980595812979930128568134994819,4229724694851616623540761934134839828352131,417240062868273520229209792352626949045192041766602215299,371176320076893378399923007331238821737753677443,3883474974522579493298498898307] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w249 : Certified 382613444 (27*(2*2240816939^137)/10) :=
  ⟨addBlock w248.bound [335106556147377743433224505885657731,70905824356960791541948739616809970162568234733187,12165673088301550491792702487845416235584787465834371,337588591367239488248374622360504707,1643193653768005325043595547445891,420657733226453659647163359345969801,188490124729002283701694247935540713882749570441,5620230470898901492051510190600317504393,68486500829216844882231292459474946697,747600065067985074772119219885309331562499209,11234895162798452099478644092049355639689,24138349258046894798356706622108986560371892227465] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w250 : Certified 382613444 (27*(2*2428190363^137)/10) :=
  ⟨addBlock w249.bound [4228370646687726070373053742559379712183433,1083852848741216348297442891614616627092065673,11072729266182908801799314047087501708169,24339877108592506475248393894912582013523683611971465,7057462973299812435522386498854702533774473,4226324614702665601347427271237406451764361,86420976116653493703455015320074128265,16679179522706159920255402796584412056457,4650625820649415191276085626115331641526543646590177417,16679376505006934573674946892335409400457,108363459419681770412377317243910687369,1438750968860959393762784442689856045402361225] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w251 : Certified 382613444 (27*(2*2630976461^137)/10) :=
  ⟨addBlock w250.bound [5620112934771611516191232004065174719630729,44560636778636549311553130666844293769,168831342208489889680008689964485001,371174220718824500160621059472796843734204878217,107179493571699305484602271929473502089,5663666389429322195546813103014304831048841,2589203814566310533150432364681,65153085624907765284328094584939547273,47556261965459031265399951818968855472684633886345,736275531845100885314416917146430459550829961,85755416232091913360788764427749769,4269869823300075188106480659121395578506121] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w252 : Certified 382613444 (27*(2*2850841373^137)/10) :=
  ⟨addBlock w251.bound [285583790151415581907359003291727026956049518217,7016629078235672829765478259169725840297097,174064055328402488340008527550417545,1081938400891882237405723670427099580321828233,87760304286391774687866017541609950089,727045690172136261984633826459205327904771465,4226316339095053072005460602787494508563337,17022182941492551277202552149014292401289,4646881273442959555437818753514667398529672287246160009,368849927673087155092166388786573378817297545,204105137633978991431297110061492992826089537452358246928777,16679719521105309251255687938025523710857] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w253 : Certified 382613444 (27*(2*2255735759^139)/10) :=
  ⟨addBlock w252.bound [24172949731105634998941783522790750219232574115209,2840051384618311603711624806669034976906121,12542795537744155657047114980702254043902412923276937,254511687968891386362689319298337161,27406059428358483683762154693102463552395,736275509133994586381079039039645591939779979,368319547046719364342114664388142234788050964107,26603154448115278396482198204885246446922188880421581960450443,7686375772849357712193525713291,11234672036089555326293215421593320491915,1653810851446374697851380541360523,1442160006998064262822323051386950256888715] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w254 : Certified 382613444 (27*(2*2441430317^139)/10) :=
  ⟨addBlock w253.bound [17192271996585426476894982033399291775883,5111584282879142609011335170187,5644070902347943294341476646800517303179,188491562081699181192085447528012603050440724107,659505449877914742697951242553739,1438748230540090311357027146899839754405875083,423294445207617634434474373103815307,168953516979413599085453415724944011,64540393316934700249133180950599109515,104211289910080790742585620928195650989112832626460462747275,185768083574619671504997292947123412850229185675,337581460693534313483623608357554827] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w255 : Certified 382613444 (27*(2*2642467721^139)/10) :=
  ⟨addBlock w254.bound [1438748259091914266258502114779419763139218571,1126733169689937900651521040666141436803222667,15791042792361886057602811787,67821885635472061507748409312262032011,70480339376003694348737938829132106379,96493473950219742477922735315201150025898843639435,984015399903862576633219231451531,67853078215676783209432793743848442763,48252760233296124448925823318058671384153830264203,70905781279935346172713900087018827902321565306251,16509080286440031704832872212776219380619,1328974874872491313557919884839307] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w256 : Certified 382613444 (27*(2*2859935489^139)/10) :=
  ⟨addBlock w255.bound [1081936338573918956163386762029094888857996427,418264248630401206165609913143200395,33015391022758864643033743574139322305419,660289752606516101161434210568587,48253115118756554274360867272272827840831428169611,71636667129449649662555842117682803387506829102731,16522341328315815534059267823805552724875,5230931630997352074055860816011,11064665305444460641186954506767792933771,279831422396280764889232946095244719590036540811,30311572660440106137585537239748158746458551484747659,103972743705370733202724673774619275] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w257 : Certified 382613444 (27*(2*3095348129^139)/10) :=
  ⟨addBlock w256.bound [4228366062312723715128612750638906071518347,47523434910024687928340200655847678089551279754891,71636531965890675696540231129350405294757849272203,1082813605810374897806005663278099630095404427,22123696873797740039536680239867599326091,24138717394432267728400432412701545804590922927499,5623515737012944615989818304982118846106763,4314117279997897584355097793747539148868747,94289850921817299114290841363888885690771804852107,6197409681288700691875825803,420698296870228988740415398582356619,45890219857658643817737906517398850187] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w258 : Certified 382613444 (27*(2*3350165279^139)/10) :=
  ⟨addBlock w257.bound [5620110255996251335776322163835326326312075,1318675148891435434420980226001291,16538810664897466199987410634309630233483,725126496999582813776930014099843407994621323,423456547884963929684679426010581643,335107035230767965037032268747967115,16517025109066264067212028715636103646091,690078883451882902612131778332811,18339290864598230458208219001262922509681742700416907,64540595092096186001559528278327888523,2876088550384686264454041308832710168873867,1191713056533650505916930268608319050779912990121215070091] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w259 : Certified 382613444 (27*(2*3625923869^139)/10) :=
  ⟨addBlock w258.bound [71077050828835489701504739952179912932155391152011,191387828488956925497267658604128899346432330891,720511449334279268428071734413707,3162340267195889900380445771509802084252106452318883723,65236123381553133082114857080397433995,1588688235384554864910566944120145580476588229371694987,413108413454678969869802343292287926746418315,181854908870201845636189025020873355,1449898595517703522752014832859184151742582411,736278831036325664016564283897951266930101387,194248822758327268891377141638047786968641113483,188486531101279483684199399718166408459669540235] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w260 : Certified 382613444 (27*(2*3924422657^139)/10) :=
  ⟨addBlock w259.bound [176660362683058260670910789569415819,186033970859425719579663699401707408685253070219,2840003781640711275616926358266855480298635,23293953033554450550511965872124267147,368542727357611652283088735510957157533299969675,310865482445632367906053017060094779548552622963198251045003,16509048686364851981873123382463980047243,1104420153016972681136807819205749016809507979,1081938398877271217246353488216701861215800715,4357673515461074192757754673982961038986379,1115562384146685189950231967314120640338005131,5552169591050659133412054731147] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w261 : Certified 382613444 (27*(2*4247400527^139)/10) :=
  ⟨addBlock w260.bound [5111470275880943453158013340043,64644197711962356519542641028631169675,1438759072881232436619961643706735949188235,4314109324009061684117643683067467530439563,4269878037504827685020895348369681409969035,181854781362764156496844336549267851,1442159892081732545623153937863875634858891,5709944820454841128973210971462196194774155,18178186635199356779669616811415542897552497491250827,501340998277377429408736138266086283,64488675527668191194994339031080569739,725656414297349405980352580094107303546653835] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w262 : Certified 382613444 (27*(2*4597087721^139)/10) :=
  ⟨addBlock w261.bound [207243706273181072280807235567106200798664535643501797642635,736295525931652278790846172705109316758474123,2834694598513140022983093026860065882573963,5663666418977739398699190058612498104519563,103822027133260974848865137858948516106046987792775059280011,1797128185590616518015612787598693209582013579,5620112934793320035137402064215139593424011,1093088750250470563102245527755226471639485835,276984761669447419754193575298425388673681264011,185635630024135501165272478741166007117282479243,252281098288717681452019452306197131,1461223319969086865162998870256255405380013451] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w263 : Certified 382613444 (27*(2*4975429727^139)/10) :=
  ⟨addBlock w262.bound [70940567484749938166164417172406365750582697725323,736274807260237817136477848157816363726998923,2832533040879497627143548205159559823952779,168956316424861137162130461492054411,4269869844687713472418889049626322223565963,64489570488979863177570507220432128651,21953555806966075371257130651879632866443,188487575515592570730916698926332914929798811019,252354309903062442087471084487772811,725133902768332901122962114347029164212161931,65153085575390192590570152789316537227,725656576463643311345773970610686509099453579] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w264 : Certified 382613444 (27*(2*5385007289^139)/10) :=
  ⟨addBlock w263.bound [342813690399854810111217453489785227,204110163514148852761789675239796165673501775766292794249355,27411366322265266456377002206612492061835,47522065723050055279511433711507510236196445293963,725139913515790638898926382759444000978046347,2876110492110660573546213264520399982890123,4229716524437946982665375464656540346420363,390802396527329644120522148712651420724956299,342813686802832743309967254354987659,22619319207788691472646117092653468299,2832533356706505273230238592740068070198411,257145241839642307460703629953403531] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w265 : Certified 382613444 (27*(2*5828298629^139)/10) :=
  ⟨addBlock w264.bound [65153696278147552416337200892019018379,6179508753912338413409447939842976271933259007594123,2832525212629450838309369726411804212792459,22296496752029675540660550270460794309515,6382208387320038306846771710347,4314106670907618038073000225954638237863051,43221514752200662872490347196477409931,64488429286527008381458393669289577355,11064646381234113536390974007986924883083,1083860984584934197885050609956901304837541259,32855883663595862412191714054465492552843,994179474318874992488190646618507] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w266 : Certified 382613444 (27*(2*6308077469^139)/10) :=
  ⟨addBlock w265.bound [1449898603250431714874533755319057621393935755,1449898597855636318465565396598261817794694283,5620155227428411598900933756798660446859,64489688522693102338491560202780609163,70906982644128347151184188964136292544817122053515,44561002317541820562065089745872554379,44560884980896607670252375608925555595,5620118252295595384988514724528123194445195,4226313817483783377485098659249823518100363,727737845109443652797767930572696767746215307,279831237530589757681787978839516365928831061387,6419346588900537249515078093195] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w267 : Certified 382613444 (27*(2*6827286779^139)/10) :=
  ⟨addBlock w266.bound [1584198376624466693066867240669907424057858604084564107,2834637914025793678249226877482408317488267,94289804038850840181729750936025328699366723751563,725139347264503796021746899372945965463047307,18161265900178442054843913411341604060527826893344651,185635722580938330144544456511555221379711438219,21977482275968641887354160195249556360075,5707905815681385424431027658834238441851787,11407689164058626869040261911932825176971,736275509133994428505029512512743117680479371,1795560828964067997769195820706214245594107275,1308536390587133281041840454568331] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w268 : Certified 382613444 (27*(2*7389359039^139)/10) :=
  ⟨addBlock w267.bound [1439271579544563924385158601597630606990183563,376927632652966479355864877119399545400181198219,305273596839280210589869119014708445217792992427671164358539,1633844723337301745169985300269451,984019067782697370243379559729547,64540395196940843188351721453723782027,185765839253961507341829265341911067959836348043,340218174550085017413616212165593483,4226361747413650114407727689719382249114763,725125135911857428275867623466745308568292491,2920334097067177077964455329668854783478923,22234400597141837901642999752698301067] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w269 : Certified 382613444 (27*(2*7997564909^139)/10) :=
  ⟨addBlock w268.bound [1082808160627890965264524464764027977986018699,2876084097249747274665366865396159624973451,7017312332742771490300070643304264570178955,1093113251889312645324254855388504804861349003,78765245803774046014786955701857690644833071321672166655857035,2832532375676993636984685859544497358572427,3050986492274446904136595089309002290760587,48252769478074155622813033235858423739003051249291,21953588135048394231828594800948531891083,1045045170785441169091763192400011,277198709613817954082384205867934407864543284619,2876110451466778027452716843103446975056779] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w270 : Certified 382613444 (27*(2*8655880001^139)/10) :=
  ⟨addBlock w269.bound [22067921149576229472205917563167509131,1818557789196357132822253677784195682460306827,185640740580117978488431990485479058419434982795,44560396935415520748156255503414004619,1795560834541233360992406294841121440312397195,64488431010826659912418226285838011019,128343295719952991261067624696532765579,52288674690034682262420604939202753233039669122452275939578507,342813690419801832701374775407479435,1449898597864295919750522078398597853504146827,4226449325925494112491201971691013995301771,473980475719084453275258424452803421882470960779] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w271 : Certified 382613444 (27*(2*9368485391^139)/10) :=
  ⟨addBlock w270.bound [32855883703830727790792077978567216270475,21953555764485070268972734902632694090635,3843853582230480764952438442123,725995620762302465503423289322080336056356491,5663666399001348853095013000280716175805579,984047649133321188363344417196427,16517293796841408479243279210325579336587,22123739460942243350419492395731829984139,736289549722666739002137194415128234591063179,725138747164792282158733136525491747158822027,792215807452807416779746860522900011690167691,335349759952496820564455733908277899] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w272 : Certified 382613444 (27*(2*2160114833^149)/10) :=
  ⟨addBlock w271.bound [48252551769327728256469220796143551872364790091147,16852121402152700043035310320090078186379,18163582605830104199884576101888649889130801974153099,44560951136734258672709966240632343435,128955986588320686781088069494926019467,2876131749372269141235083029806016167218315,47521754949930777231961193496010082513426239524491,252110757584589504447818345044445835,2920325891436639181533418628614541718260619,7015951204331079681385838113618741151337611,194239937305379727351052547406144806705033186699,26342388175677382251089908862215374306130795105941] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w273 : Certified 382613444 (27*(2*2325596921^149)/10) :=
  ⟨addBlock w272.bound [97146315952018190565367445181679167664144977045,17192303028673979245509298310284409506709,65163427397970534897915587283567840149,379478158237295218274133260502736288814009493,94291820569200705130888549503909915146194455701,1678459386135120334662739873288182368940184812655021973,24869479707127237127394084896600831241619816254869,758759245190119139705294565821144604569177237,1082490358144064751645721451524910458406899093,334992616876019908991731592792469,43220824872985581865308318300918712981,1329450214838001052427798033402261] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w274 : Certified 382613444 (27*(2*2503646723^149)/10) :=
  ⟨addBlock w273.bound [85880692010875679612950826019016608661,16875904745635301047088332267743645338773,43272977724399615768864114746928728725,5664346952133773061146138713971481877220501,72378878659098492019331657356304703480380275363221,16509080043054211330019097507574070053781,12165648825100822145946821788902421760879579448282773,11072932303323510586983335703244530060181,1081936347437189339069622306089699374736412053,185634125466989168158480288266486369694705585557,24869088921483344077418303142284857457133115215253,11064665426342304169154683104071835257493] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w275 : Certified 382613444 (27*(2*2695443059^149)/10) :=
  ⟨addBlock w274.bound [65153083997955883416221779124325911445,1014605517244587071271269622679957,1438748233291997032903419330881554925446565269,179264423553576074023277114686114197,64613046105099376679472135778465548949,251908423315103527435142079324031637,5790454730335975042196740249150004595605,85756078640277094444766838073718016917,21953555885006614089554983794100276235157,2876073380316873700796992345401279692999573,725996238759943159989359520710149653807173013,418061583527379963435257890221656725] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w276 : Certified 382613444 (27*(2*2174395007^151)/10) :=
  ⟨addBlock w275.bound [11234817034965229302570641978750294231957,185857287238499823635781041718124574149834378389,1309009883259259380409585791601045,337580825008292561300897337654446485,43220785613564067909329536168288652181,108363377973205179588770489739273112469,1449898613967291835717560652912061995242294421,21985457154793917921843880920865076743317,282733486531670839841628621340039611400169131669,4229727293565694615814930602317791495654551,64489689748872437843157947844255484567,185765845030786374063469699500249105589133315735] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w277 : Certified 382613444 (27*(2*2338677941^151)/10) :=
  ⟨addBlock w276.bound [348006459571237772070353654091156119,1797128166887692946970564634497066639630864023,1081947204338558255944897879023415053294832791,368720962502620655069202517484534825466554813847,282730330002058913484004976505640434275829877911,1581930856964053335617107072035780313205094609899425431,342813853214040779896811820944525975,3114425666857187280782934263180734491135314987413999255,7057462972695106544314327678301226731507095,279832462299194969393448746597378521346576158103,85756810708472129877917641686133443479,11234661661822096384319070971143128288151] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w278 : Certified 382613444 (27*(2*2515364237^151)/10) :=
  ⟨addBlock w277.bound [65153044969141239129253821211321895831,4228491004510546522200125783125790080961431,2876131063988753922336827105217012778339479,727750031482095966244737684350327873270647959,8994259423761602722428088682903,1349259061713205142304234969958807,97147668234069188014467416719425268277293550999,1582878236385464090062010098725727166433014842946476118167,185633069230583802888488169170077217416400800919,1093260912787326708955767585665421489761357207,65153573167329365169425989732421274519,7686997169686201420574615734679] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w279 : Certified 382613444 (27*(2*2705386349^151)/10) :=
  ⟨addBlock w278.bound [47521757740246185256859175807595001345905941614231,65828041400817178444154419142502845335,97146315951943448864946952543226198945767689367,276975694692270880171404192683401955695996112279,204104389564014799595422889012077273995346209320432459649431,16860017772511073756271400785016581983127,6366669629990878263650145454155911906254923367780247,78599165983848322872313751,107688339152221226311185072565938752407,65153600477683014379175665327254735511,985283703265852366554738207426967,48252554554198608520305878681290972121259651698327] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w280 : Certified 382613444 (27*(2*2909640311^151)/10) :=
  ⟨addBlock w279.bound [736277551503194547622194703883600148254755991,335187665340429451117864269910968983,65154547174675297213449623801106598551,368316535371657045494160730133421047489432727,1104411986904780097325348879332615192810687383,11064520845003019595226742366224556952471,47579466055071640234015764298059738018570138619287,85849700976767195314025586495873944471,4269885822760958470680779057245186135886999,191389222285366339325815433047382333959612075415,1451292402484445040576705342832134243660270999,16522331555373089920424533589818802113431] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w281 : Certified 382613444 (27*(2*3129385697^151)/10) :=
  ⟨addBlock w280.bound [1958997107131639742475085261769367,53054873409427688860129464551686888093742320532808597835682199,12352800324902510482319944270164733630383603306139543,47219427569793520376577153001502738839,87760304429451248811824749378483457175,254504557291658417779987022290553495,47557332042726475528584885549080494707696703180439,1093091526688404030418562714764675755557194903,38457250478067122855315057471689991851159,423415981274496611256852921600379543,1014603045307555386535756067309975,769909460887708735217288774593091634167745687] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w282 : Certified 382613444 (27*(2*3365958917^151)/10) :=
  ⟨addBlock w281.bound [1093260920679577373422936232030933465578278039,64571506572868325607238621204867386007,94290426787937210300388805470700291627133373591,70905911651299088327818205001800019309705065729687,368849935710762683628919529167921914823117975,5620064322833001703083844306064182676375,168831199085990509036052912481569431,185632841811569292043233164810577692429763677591,304783196236117028471198294779239864474286913960137474642071,669638732630972646938957949504151,16564865512477236303818144791048529185943,736289549722746622190807274479294222745537943] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w283 : Certified 382613444 (27*(2*3620023997^151)/10) :=
  ⟨addBlock w282.bound [207242922443991265642901762659642225057762419046443391455383,117898694785492737774192535,24138189700634872288334479568470837308941632664703127,11234724274069871381375678843232184896663,690088809374917802557954612332695,188487339284100566717822859674920545666696809879,21953700768919306901333097455456291479,4270553344438263843836966846895676056865943,726015747159043698153821363895152948452330903,1318675184733666628630028649040279,725825416336667211154303830784418945564871831,1093090813160353307787209725649952177340615831] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w284 : Certified 382613444 (27*(2*3893550299^151)/10) :=
  ⟨addBlock w283.bound [276975876910118555591058951209491262418179656855,70906182519804922938230592810372348133526802861719,254504251117249078900532370358340247,334984680317763220097651424737692311,747599446426500261589964882014096941810519447,252072730744989390418011162342918551,2576203251352164255726125386135,342813685441894056558686161505160087,64488673092605204918081850670270057111,282729294255569724640387264749032789293871729815,262333091607139880696368032674810263,368320076998597087120995837273022123326600187287] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w285 : Certified 382613444 (27*(2*4187540369^151)/10) :=
  ⟨addBlock w284.bound [45225378517322112007052773425010117527,67157272863759042971111574111289543575,371174040390447468094274568904073543933889941143,174064208857155988057735934274898583,87095693760254239263339786319448574871,4269907773169619217696094034827441454386327,65828532605364077232460938545375546007,29870163078563768953620334743,659504858113263940374679158851991,85756078160074824931022512342342240919,16509038663288866079373360946419026824343,66523931819949905541126503921574939543] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w286 : Certified 382613444 (27*(2*4503860057^151)/10) :=
  ⟨addBlock w285.bound [1093121417305731859293495949367532920897604759,16679321722921951179401978790473468152727,64519625397030203912835495385025547159,12352641131274134421036005868050612920356923986743191,18166494011313228597711405092110187048535580526448279,340217537080090259665849356207196823,43220785655035391816653508774656281239,65828082114039746926230106242055473815,11747893686932501269188250928997277305751,335106531350487641940202844874541463,171429397060394461437455704249272727,2920348539420774895359208045585230322928791] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w287 : Certified 382613444 (27*(2*4844031947^151)/10) :=
  ⟨addBlock w286.bound [44561981501141618571050091876195175063,1450072822425764860664038220857158624096357783,70965010489800596265399509979078162137737086832023,337582735837257412487995391803984535,994160265262197820957131159308695,11234828770469627325044492608519931628439,16681837453139909045039273646773994589079,12165810104080050264026017196987246861465486382010519,65153692738593501163322805777919183511,70962872407896162728944096762460213345438248144791,5795018049961081247532506013562783083990167,21953598563970190639457755055178531277975] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w288 : Certified 382613444 (27*(2*2215578383^157)/10) :=
  ⟨addBlock w287.bound [1024739248391475082570504779663767,797861857541455719524734946003061807355109491893423640471,16509037937955344807546379473259052469399,15169654924574735263297374359,798245171247765888787867278675777796718971042625322290839,282729459838202796998554886092005529248649383575,48995284441637337889386409554109886011632637513373,7686375781813176046805158398365,1093086674673916061344294199806589307355204765,1081936307557712755187765324956464890532531357,71636530616333487064240256041465425883192433512093,21985494859043954601485084495932361629] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w289 : Certified 382613444 (27*(2*2376331211^157)/10) :=
  ⟨addBlock w288.bound [4226313670253707070912136425421164282448797,3007432924688232043581446085952937828617117,188488823489363434761315455562905602988048846237,7057462962151641338955799767015797600095645,43222732727361908616651344313858984605,985441472691228310631367979370909,1643193646514339763483125146782365,335146937730428192281873260550228637,501584549377320910381892373297957533,185638295996982724415032977042962483177413741981,379477629205148137973981717149715641317264541,1308533893125877347886996097534365] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w290 : Certified 382613444 (27*(2*2548773581^157)/10) :=
  ⟨addBlock w289.bound [85787271708664745393777742424110926493,71008540237782827444364978508887377542133035765149,277113288189636490993130169812841674613266779805,2876091852575004979165958264998107986332573,736276827054100722490812448847400352319081629,43272870801824489772195735555439790749,984807616249556622832909370853789,1584175049557122797767266400123226136032260084315000989,2834561672955479405324154322671959473458333,4229724947631207035482431160874084654714269,22296527864304091332257644122024345537693,279830208436278317803057822404697942511548829341] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w291 : Certified 382613444 (27*(2*2733644003^157)/10) :=
  ⟨addBlock w290.bound [25230306044334778956101519517,4228363481821047008723971337065717744995229,335001901416092089509917898639773,12352797515003508573664687740196492666536854624472733,17022120661898104594951007507442481957789,94781003012350766744158994272228794497610091677,11577644349819745843233503666449255566237,186124854663922849894446503954121284124943256733,5622832534646080745173626260231796697402781,725649170684019743270160266198955044391685277,1440316243739820189011043571510106875222494365,2832535044349933604878953846910890304539549] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w292 : Certified 382613444 (27*(2*2931909269^157)/10) :=
  ⟨addBlock w291.bound [6556576219860196495605948238374178179161431126773149,11407461615941730053286321219892584975261,70906402344673252107565861199601388582844144225693,16679190545720398299647235501719464119453,1449898595133147771521097904912060612415523997,1633845342279005610373663980980637,85756245167935421575105101686570158749,94290471047958049347005136411693289485467061405,43221273701754087167411944986859080605,1083504395082969580082862690297632694498036893,94289803514042828351036741853192774489871516897181,279831760296832138942190442156474809961547500957] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w293 : Certified 382613444 (27*(2*3144600839^157)/10) :=
  ⟨addBlock w292.bound [21966847922626332492679931073037453167517,1093089452030885936051697538593864486059445661,188487395849234593008156933484715779525230529949,21954065044456280831494997284220630403997,379488523557366082287598190065597084638055837,185768129172238511527109647696818597184558796189,185634237641933150512726463250239487624794672541,43886277221508227930796749090425605021,4314114555213919743627190127502268131380125,48252759879402511920046801118968949367383760506013,17022119820058986921763539091425232489373,252119319177880907668973001607285405] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w294 : Certified 382613444 (27*(2*3372871091^157)/10) :=
  ⟨addBlock w293.bound [65153287139585957861408838397216361373,2832596188670486925193386733798736381414557,4269912407438078302615285739021488046017437,186040591403769466442791336768960623905063767453,11235067300956110917866831846674980080541,1797128166867518723115937294967951240715766941,44581448851026039845087873433209080477,6473675323988240981831989346418786110109,501300434091694659328059996224817821,257145719873747011231918709172537757,188488774488903363801635551912172354703534525597,47521754949931420752569372493985615353595100073373] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w295 : Certified 382613444 (27*(2*3617436839^157)/10) :=
  ⟨addBlock w294.bound [51917986309130346229434845159620488351075997387933,2838744605457146041536899990698758954093725,747599446966499134227964146987313253392911773,25385048071352171130830653597,4226316470788664972896804272362128011234205,70963448174633427251505346565242035825655524167069,23958566238626584388859477096483195549,5114557768200024309517316589981,725144621641188653233064784359736936252509597,371218816786635352308950883611190063345370336925,797286984461547122043249715847446530314387187333005512861,16522839453680381524346499141810367302557] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w296 : Certified 382613444 (27*(2*3879882053^157)/10) :=
  ⟨addBlock w295.bound [1450072856252859749094737623280388000365743261,988297449155762659374896703015581,49725471339199607443352798457765935437485178294173,5151077482700495207120632088989,1084898135918530393588544483070884430860717213,4650622546320216158654031421033086299991428173114052509,259737414012896419666778850210417053,43886051183865043151187711255010020253,72378831783057567668691708644610191107347241045661,94290558221980390424240292274532943642485132701,16509037816221892112470420273111382035357,994160272735379665681583312145053] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w297 : Certified 382613444 (27*(2*4161333101^157)/10) :=
  ⟨addBlock w296.bound [38457250478068987105232198743298654014877,2153940090032745221963565452088249070826753693,11234672675143841704050468439326429481885,257140795166294565240829232083569309,64644361068517169829154261541841472157,2832536373576702591217324236954851473034397,725124436935035309671288004067901922072530077,368319545665020753282035495598913863301767302557,368319731481807997096506109234049357780229623453,45225010895563037548453635518892673693,428486583602524229719350389734967965,371174040369867817625414412635429403247531592861] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w298 : Certified 382613444 (27*(2*4463180441^157)/10) :=
  ⟨addBlock w297.bound [252030742249350316257242593555843741,1083504320729244027182291931122906361568890013,2840003615487219955580422789456129970998429,11073025785424769393708591943380063554461,22296506893356414459700135399530812869533,87760426922095300413961796509124332445,1472384490486929493527952375726749549817433501,259858659300040076088345031956302237,1633686274247920537661922358266525,188492913002695856987747444167917343315148869021,32842591383306826184641375502197605862557,1004931584358462531525729153649053] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w299 : Certified 382613444 (27*(2*4787053079^157)/10) :=
  ⟨addBlock w298.bound [27568214819002426365334420721341481421725,5634402104239918469214759798921456646556829,337580823171376784641408681505917597,1570235173367030686743529338997381889854877,2876107940236376017893955821785469113928861,5663669279445975919798677387108574591388829,16509049037741388083855474096563392023453,43252185282412527916570925831604865949,1796431271321973441121992949859229565671116189,4226348455174256390617699795826978453261469,4269880489555451780697830175303974460525981,169035132202226389160059544574823069] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w300 : Certified 382613444 (27*(2*2254423469^163)/10) :=
  ⟨addBlock w299.bound [10839281739656763698858755997,1309334252793586462188213843855773,285585357667465486531923764422488833182371483037,276975701991795835136892043272776997382947015843,1388410833352525757184981797027,2576159724525528390919340362147,16509256131760057517544609969727922178979,94289805791820534017631075132084100993583426506659,1081936315977600865124119493100633125114285219,368319559772047273441162172779207655665611116195,12192126488628203560713752490650652952275873466617507,16679210759439497092787912629510218648483] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w301 : Certified 382613444 (27*(2*2411769089^163)/10) :=
  ⟨addBlock w300.bound [88424917478039953523270924416813173667,85757951555702449287881812963428771,11064551936193829800567390750903346465699,11234703504248035454027417128309488421795,16519672811773696127622801348924448902307,2735268458633051453118497491107,747634112568015050319084546683981999825161379,4314106520260117849537641131510777298488483,984019157396278091234390920071843,2832638723966352010854363038769052199620003,43220783160586099817062197588142262947,47884041567678726972296834680038820259] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w302 : Certified 382613444 (27*(2*2580097511^163)/10) :=
  ⟨addBlock w301.bound [70940287640409410176507259851976166002373343251875,335106531372275348479687810422737571,725127135662523975428241215479211411280170147,725144634943934661872856902861571433407646883,5628203243037574797696653402285342002083,276975869618737107879761858595436600613600169123,47624771248505502103886392336682669125524987383203,73109448806877427891785863359162202763378792664739,15014911940085304161478969507,758753800806719790957856063525866724204678307,6179417414153583094380486166350088512407335669665443,12209415376284501048105513117550482112840395129688227] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w303 : Certified 382613444 (27*(2*2760099047^163)/10) :=
  ⟨addBlock w302.bound [6379111090810302039553284966819,7013906821371602918836684096445651526028707,251908562583310722390997554906335907,16517024297688799655359606952904658455459,2832559775113232024890130488307177699347619,16875967292742095992941137391738552519587,16564866553647634809098500057274654985379,188487047386725372612762893271413315613823012515,725996238085553655594104296397521263349927331,16852010236594531245483068349477642898339,85757911245628333440747766917302947,18160899175486915343846909957126225518702836029525667] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w304 : Certified 382613444 (27*(2*2952726737^163)/10) :=
  ⟨addBlock w303.bound [3162294241613437065957017691178918418002723545987878307,11917944088505976906019251453461307132579,11072643270051221124567369629213685386147,188486345083808107879683665218719227712854887843,64540719062791964007637684324592061091,27398104790912471037469536979252427951267,5663669077737492260910972795636796517452963,1613662205602313816860423882355664252373923,85880835589303409058722613717043619,368839039039525645921804954780786713422138531,259737572774053110529591112671234467,194240982822796911138787581381024862310993563043] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w305 : Certified 382613444 (27*(2*3158781011^163)/10) :=
  ⟨addBlock w304.bound [17532553877998044302938163128719222705059,16851989106127882343654782048767120182435,2876111156764125400407825664845934188759971,4357662673935884610753076481522754994375843,65153042814156983635391029944489806755,171429502144012737605665732008675747,2615826039896946618729018099875,1526550584907800719191514869571709796158371,128955986588315779127791899017945615523,1093087395447955390179406428438160259850505635,2832575575253558564712630450726522193382563,459663397990226817703714486099724085685742800547] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w306 : Certified 382613444 (27*(2*3379254689^163)/10) :=
  ⟨addBlock w305.bound [5663666398187795469860325834157632347901091,11234803891968759794833936845593729502115,5620160418255986352078695591047371885219,21953566189481239572881978845990900010147,1093260939205696205111675556449516398415776931,188488774488914398066282765878083498248848346531,252030607980084366192901458450123427,188487047389384664220977520886982195604077612451,4694813371729263197683085349757301375296666067469143715,276976742065232681996525078798725988459668638883,277466329288385168882518149994040443720194920099,105753009892460971164650986775314719740078525603] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w307 : Certified 382613444 (27*(2*3615087029^163)/10) :=
  ⟨addBlock w306.bound [276982167564721499467862493855191462006341438627,43221339023268572921378592460707793827,758749734496128283936975318908527274401926307,7013906830213507945465537942411235209317539,23293628198709735131154489887108303523,5630318809652518921626877857487650432158883,185638671639400071695752866928049830561032900259,179261739750354433581365357553322659,168834199367101441371104691438946723,16679522203684761662722000022488621321123,86431076275730866046112941432910711459,48252553114804206828700859764854838205940615679651] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w308 : Certified 382613444 (27*(2*2279203877^167)/10) :=
  ⟨addBlock w307.bound [11064863474005391137552219179643756022691,2834595337232930001822337752420375907339431,254505023904475523115860751607466407,1570128710512410883329028259559148985191591,65153043701553482733711633731726281383,4232446759370663068306202104948710068128935,5232793188097501452970475849895,5620230472185141139885624384088135895975,368844483466490462001304528158321877321059751,725133902747200928252096888346197648841444519,71636664333009467105326803848439652868241198223015,188492914363825406118071110481149148794223660711] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w309 : Certified 382613444 (27*(2*2434261337^167)/10) :=
  ⟨addBlock w308.bound [86421342774686420191324899816984611495,22618650680601768287053241749616790183,97151891138242472959930479785491245990684069543,12378947781474025935062890302345883043008271942225575,16679179080814475602289019658984929299367,11234886928140034547076972666062457605031,7016629110527760735994415470851687674219687,252277453643345037296035197954099879,4694771573598601140133285631648796792235542454538800807,107688461472420033488912321963979770535,64488592002532592454656093732110011047,65828207090112744689986377699868478119] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w310 : Certified 382613444 (27*(2*2599890521^167)/10) :=
  ⟨addBlock w309.bound [85808041220621962542000455124314688423,2876073463425935101326063535337497924144039,1439623463649559877003727198655136212110609831,1117129678966475526451908214754567322536840615,18160865200921436248722904276950278916777497267211943,417240249940482965194097326748248140536361952379339608231,43273586192206075629189915527257983655,22126355284578336083150792696857950620839,85880838689129210512934242203404711,171427812649486130313993731636136359,5623513079237350415800959024205444943776935,15326785754308186534659426215] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w311 : Certified 382613444 (27*(2*2776847807^167)/10) :=
  ⟨addBlock w310.bound [1482334478696746701409512091207787031628711,188490127451250671072351469918958538790977997991,188486350488698369624807832456985547909182459303,5663666512382554382729837221276826582060455,725133732678836349235923719920423900288060839,12729773686733648675999913829607883638377573245062567,252113605151800468465423872481626535,736303390314322849755760925768478202585091495,40092839586127975934470326695,24940201290175704611746023591,4650622478670977227340710356035375472679032096739889319,6188183703286654291234804897842651828029205417758375] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w312 : Certified 382613444 (27*(2*2965818551^167)/10) :=
  ⟨addBlock w311.bound [5838571617861906220223009724878254336445607,108363378932552360378436610073836587943,1629820622974920185377974716059560635557325836908302247,11064748340828659413751170835768655416231,15791022467508647907143125159,340339231513382542010572666411092647,2876163850970055437509470070918619738082215,65155154379312882755151788338901486247,176662485741773566165906957443074727,254504735770783903729269831634061991,276977275460012577555770336020358987025756786343,107117186001007671952100255240632994471] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w313 : Certified 382613444 (27*(2*3167715329^167)/10) :=
  ⟨addBlock w312.bound [44560519857909717904890410063993965479,2876089858210668639341810113001977344232615,20588040522181750670068746151,16509038626250016784661178060113769728935,736289719884617328522130887392920368062991527,16509039031898198790790544451621195549863,417234079481579740956987809079414642332469284922031148967,6179379520396827613919566877612819935804523070100279463,335187499503217987761077351788513959,2835962679263988652911405832944537603083175,11407523012620009477301843120842172336807,1863777428252273993762326644903] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w314 : Certified 382613444 (27*(2*3383244959^167)/10) :=
  ⟨addBlock w313.bound [18151879964107997278637810126862550818055949249744807,185765823080131116717457762983385397158215093671,254505035410896868288214340992961447,16538282128974721975605247847647964105639,70905779709875319361134737386450030582799576534695,171427333104900771633643273772009895,1440664709083186572530033741085066670442745255,2835920227043596345478024697340480572820647,65828048684706454308835924180235651751,368497950967246906494637579471498951301719199143,4226313812332196214004962705278436423961767,277652733403751562975096278808367930411234168231] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w315 : Certified 382613444 (27*(2*3613510247^167)/10) :=
  ⟨addBlock w314.bound [5663669181259702635095859872966535883328679,16679189602757367430726171989706344827815,1093087431614716617275048974846337355786816935,118404580704227329518539438772063922397089457704871,1526571269513990134851152531387436923161767,1438748222543932877306983678125243014401690791,337580827523462470792998008293362343,7016629088742200389825405393797581558188967,277377106789908115732931145222503446931556470183,4269960425715959480322560294729663023877287,6194029571850178811678087309870882796343815131696807,168955894136191925361197136878963367] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w316 : Certified 382613444 (27*(2*3859435817^167)/10) :=
  ⟨addBlock w315.bound [797298957003013866586959595472312254823310743638112014503,334984835055986662367520748560911015,70905779712597583691615752654007606214510509100455,1081948586226057856224418371059384502989950119,1526615725958575206283912221861515386883239,342813690399854810102773762499479975,5111528560434733307762544806311,46555118441239379413012008801189956263,65153696763420047778338596159779179431,185635672899713249120052193928746958658255522983,1093121417970423720056546766477332249420696999,191387827818933203459692534356254153289316502951] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w317 : Certified 382613444 (27*(2*4122117059^167)/10) :=
  ⟨addBlock w316.bound [276981451745512260261331170068018215145368260007,186033959978387209958161883324455689079131803047,1081938349176671286028192047016827929962024359,1081938378263894686369701357845811404522458279,64489008504608094574546737490659576487,1014599267246743527938493046262439,6133312598174620183636125272470369274791,251908915647754103113521306587433383,71636573779841163529925833408804681705623548267943,70906359529928470511928361882227421818469615341223,85756077689502867090446298959493401511,5111475121985734621540666509479] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w318 : Certified 382613444 (27*(2*4402750061^167)/10) :=
  ⟨addBlock w317.bound [418061425103007371714326737893919655,5963088216433217435363023921883348929447,16679412709014763878865966666962612456359,59870260497984830896015271,1439620034005994032515471840839990542992608679,47567431060209350674953295411262046524119140077479,24332800604309368800940176604175516518963685297575,16851989546280986329174752598051688221607,71008541587309030537295731052480885082553495915943,5620110255547066340371979457385414098226343,204105470289675006176525519698355239124057976961244491747751,48263922318243120908908397972345263735840927321511] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w319 : Certified 382613444 (27*(2*2172039173^173)/10) :=
  ⟨addBlock w318.bound [1673775714770876708631022093928871,188487918509605454329640228639546577333093338279,368327424108987025707324197724415234876443815,368849935773070258928489391934892399678393511,8919364061051653377409826359719,94289803521278465967452548667439923617585428369063,11415976678241015742255175635294516218535,5628203404497968060667808509088688900775,15327183736500531732196952231,188490124728992506308900997100143577324877712813,18166494979086818129364860493319714496924741106732717,2876110450738988259535066199140203898801325] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w320 : Certified 382613444 (27*(2*2314488941^173)/10) :=
  ⟨addBlock w319.bound [16509071401438599005256523943409927523501,5111475055100144628030672931245,16509048713710072265607821169124047784877,185634366898658209175674049806193738538684976557,5623513192797144808310348460663005224045741,390791505225087372165121535856665180422212781,1449900652920001195389059129090384596369345709,1081938444792776063863278249922335862803860909,22304471874088990132530715403896969431981,1081936299600558377654459640780683629363006893,679948858181945417172485123934637,16679179512092685904703182554974005169069] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w321 : Certified 382613444 (27*(2*2466365513^173)/10) :=
  ⟨addBlock w320.bound [2876137188365764488173644972538624662899629,1438760555421852373741777770990584410059640237,700223840778157037238072617666989,252031687441461870893288522312256173,259738868155885754078368871390316973,12174646205696047213542993326975287480423836304871341,117730919793886930442380930650752829425492518833581,1093096041684681918742795446761630575957052589,12088036744204104088369507081868917672877,97149103545092657701944788842098040900497640877,86420854417244112892494474117427432109,2656016301797041019257274173613] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w322 : Certified 382613444 (27*(2*2628279761^173)/10) :=
  ⟨addBlock w321.bound [337621388723216765334485041129654957,355437658452816880391509648411053,984809524371005563381534994008493,45225055261464837910021748090963561389,277109675585945595664338602719759525582738361517,47522723029110093939115373171611227328685852266157,1083523392937703735360158277699987135202921645,11072506230917621705277020040664094804909,15027548029562760811543332781,251911267423711427313421020364999085,43885398307289302639919728751163673517,1014597437110308849198260701432237] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w323 : Certified 382613444 (27*(2*2800752293^173)/10) :=
  ⟨addBlock w322.bound [66492696857724254261442111840931482285,24918402699354240584497694893,185638649869304042733499498368981921220192964269,390802393868835583379949978773585748805749933,85756608366733419987145346527697504941,1093087389733694691031198309194513505018121389,6183118018615261994008968272479154176390105004377313453,379472352170674190120092136431854657898876077,6303451063937115259837725730671078607789,994180807322530477480771324676525,2576203031762122828104569129133,254504724631212496879531801111890605] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w324 : Certified 382613444 (27*(2*2984582429^173)/10) :=
  ⟨addBlock w323.bound [1796431271424795554351945259932813318303845549,4002887726531017618294310766765,16679221091821613431420255375333534665645,4314106662835231394606117113494663901154221,259744713236056578282166018934246061,1104415452877162590622109366867675140942007981,94782393410241999887651203707207535062604254381,747605550781455963626223633735865212294335917,21953628567501770553384799344708508257197,276976696231872310235801779832904375760170716589,168955899092844969006987323917011629,2615831680892954793887832279213] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w325 : Certified 382613444 (27*(2*3180376811^173)/10) :=
  ⟨addBlock w324.bound [12165728293713942627604291383940837070018853301456557,5663682401053062763936882959656355910585517,52314163336273745313549865415902415275473132961658866332012973,4698512998221737693881105668494332479402701046200078253,2835956466703447067991072418106060635573421,71031377550386926434165298098739471902638798474925,109723719183389496181499943050121382573,11577737788503978033323258284013959973805,3116656903088580233794319555850805656663484811606036397,3094545376651045527908384263859083917593517,27398073553456778982651511243501825232045,1308533895402916340407728953166509] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w326 : Certified 382613444 (27*(2*3389057003^173)/10) :=
  ⟨addBlock w325.bound [335187506885351158181316917459618477,128592525808230502216820608606682549165,185638301425487811289931173770713430574873119917,1581930858023491499402068080631691727489234696977715117,23958890757097574241505086894547340205,368810161405408253063106432908116163689632697773,7017309642888421513764479366610768755100845,11235015723263236248592922853531501136813,2838650380866339750613589837556441704631469,32842591383325433402987991167652437101741,20285856326863636482691368877,94294608162349618356000895517503571349914193581] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w327 : Certified 382613444 (27*(2*3611512403^173)/10) :=
  ⟨addBlock w326.bound [5620396664321931981558313025298069523373,1082809500468948504589705803260451765500316845,2832549559877303519240151398222295283862957,188486525093168944437769795715976722908667514285,2282089546582809185281914358401709,25075620057202389037144279213,4743410348001158264657972829515131012149835930255822509,10994139232270073833282668461,725663420028907271735231412857824030455041197,2834575410079140741252539813805355757145005,185855031678081384606595031013884922190836862125,4226329762865009348220265753859257590680749] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w328 : Certified 382613444 (27*(2*3848373143^173)/10) :=
  ⟨addBlock w327.bound [24930491956684005799694633133,2832517489047284490777719293678090717564077,1328978533164583460765786867304877,11064583110732815940102772936103424756653,167757370400054584084141,98780485841966362333271628662639021,26602762122882099328151628166199808778101787575783422216966061,679942048907337921721685531625901,1633056789011547028395779319793837,1439445131682708782915398427249713580033248685,108487952532918575013805871521367395501,64520559615289160667190808010510895789] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w329 : Certified 382613444 (27*(2*4100900189^173)/10) :=
  ⟨addBlock w328.bound [2163522441485889114238520308839813564116307373,6379111271373518218623540988333,725649808734876335957519632525997244425637037,1967712204989433925253416619281069,21953555641691321677627642203949969378477,2832517494361275811901989665809151505927341,1318833549246967179689294654540205,185631855273167305149160640838794586943962681005,128291372591057033533091175581881666477,2881517900978336560882678025979108556868525,1449901375217760340899987122548222898982554797,1643194270330355818643171571862189] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w330 : Certified 382613444 (27*(2*4370047973^173)/10) :=
  ⟨addBlock w329.bound [1461225978425079694598667144634669147222248621,257140953627454632962359334376114861,70962914219751775546599391884277622731616481643949,21953396691803961180080319674334907053,64488959149777646035277660688977431213,4229716718875169113277899316252496592964781,679941209682234717065781541800109,8411108887125031384409148588469544106134957,11407471989949853675670451127663318862765,335593164360727928908929943266986669,18339199565348759592320142360323230354840575713414829,3162362931889414588468766184860337506959925796158509229] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w331 : Certified 382613444 (27*(2*2208207737^179)/10) :=
  ⟨addBlock w330.bound [335187687642702409032295216569977517,12165633919744113653500727206785134892824870824119981,5790703960552362976220530854240681659565,16679241247559552333945749033740994939821,64529967181229322082753048318235970477,1958363274531192505442746245253805,5623513099660786183186316334740015406714035,11078049261094791354122004139732271172531,5625565593839302192120797599537501353741491,1014599911913540863774568624228787,11234816872856343450324198811413504264883,6458960650933339336558779631795] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w332 : Certified 382613444 (27*(2*2348152577^179)/10) :=
  ⟨addBlock w331.bound [1339115964017182927999670078736819,18338963256459166501926510120189564497594577307635635,2832596926017523785180474344511819307486387,24928074107216636910682179763,690101804071329496709441549306035,318871795406536907490995,2876131063988612776592278609196206021610675,64488469871317659964395036333572951219,984807620936214821476438440085939,340218653641347621433621980384529075,44560667348927563299814391554472217267,5389380476055479923304336918707] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w333 : Certified 382613444 (27*(2*2496719801^179)/10) :=
  ⟨addBlock w332.bound [5790535373163737744755967049278568336307,1093087371155618138803185267889076320560811443,251908562509864309929156622093060531,97147668914675541357079292383777832760647421107,43252064893981609524236892505658035123,11064520803487426472245976471197283191987,4226316636779106662765114636538785166461875,65153042809579990557848059400526957491,5710625395652155473142379329570672397585331,94289033013979676963103740933704348222194388147,22618650205196601095412995610568100531,4743410282847932216950360232939155522085220999275810739] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w334 : Certified 382613444 (27*(2*2654927909^179)/10) :=
  ⟨addBlock w333.bound [5620110306559316654600918376652549600250803,85849538554101586097314415996832254899,5622160081941785331951059125070906230377651,20588060673928520835855616179,335187498811717251706983490998176435,43886003728386412382597562517998602931,4226313670264001161932164660462960224439475,21961572791348783433725941518167060581299,1308535865860876490638876828567987,4269873105125622088284490238474220990303411,26342366920221282387337005506315131613892115500211,24869825368693679455669472536783402726658327776947] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w335 : Certified 382613444 (27*(2*2219743931^181)/10) :=
  ⟨addBlock w334.bound [279834907408775450360162820130214106706479484339,16509049536918727789726422733921433619379,71636529178342874173828809393367106852736315493811,279831191549924583931790035353731872977696394419,279830190758216723527521112981461427243824385459,2615838787943841483683011823797,22123696825780664449782334349982003563445,1633052439408294119948169595652789,340339231477667521909431019947231669,279874793423139131141886648229922713727274913205,3965135617681860480097799571637,3114385644266133985259717437807359328749461796776513461] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w336 : Certified 382613444 (27*(2*2358738029^181)/10) :=
  ⟨addBlock w335.bound [5649388019100073238867048331339622845109,3210915081030451779378291249294802430613093722805964725,390802566679089513531476470199078656266275765,4314106829110411671702676677641950985129397,994315046235377888660638945839541,102899864657093489970507609052029488653776391349,10075279018698268844549408949,231477196724325527389877,11234803851396514241223588261504594807733,128955986588315853253814969384353860533,16851978841960974723752477532759513697205,97144878599627430114461863435856612219234881205] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w337 : Certified 382613444 (27*(2*2506490009^181)/10) :=
  ⟨addBlock w336.bound [5963002748519231072224631513356810652341,18160660033533608852791281793700968063358392095936437,81054797999469645945046965,368319545685558741529102693783016377500944895413,43398699068136937759849074678825159349,11234672675143839281479921342195752045493,1633052453858329698195207323454133,1957570992895826474739983902378677,21953376255882539101719851974185126581,21953555887284699994285985516480634882997,16679211000530483647681619343819096918965,44560523745660287461611461115170327477] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w338 : Certified 382613444 (27*(2*2663612729^181)/10) :=
  ⟨addBlock w337.bound [254544642008327048334393605886773941,1308551284647244540367270404884917,61683684391789500369668021,23293648180350464474648752255966317237,95020555564968413112615106356081895642030567919285,64540395772881575581931472104833616821,5230938942337450208195230501045,4229719183523149628601673834455278495796661,176660198803586672263688403490769333,984016074635733221835183266663093,285583795093474029075501667842609548257408519605,1004456851882857624045142476130741] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w339 : Certified 382613444 (27*(2*2830283591^181)/10) :=
  ⟨addBlock w338.bound [420657575366903290861630550190656181,1472896241319126999656482472457505473275694517,5628277032436002835553416160719541003291829,86420691677803773633595778959453391541,1190560140036979547173791584195803920302265915378621682101,257262498510110620350260138096265909,257141266425558456842744189189687989,48252550327211048483684874132300699648840100286389,725125135828780371532468643653603522531233205,4357662805760867325154525243257987097103541,11577820865254334155674038688137805499317,4229716555896270267334392456488003356527797] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w340 : Certified 382613444 (27*(2*3007566389^181)/10) :=
  ⟨addBlock w339.bound [335146934720203233483284144266873525,11747885979471946259643959457867467525045,6179420309072489953822748932320428379707898292932021,48263923706616362639214605986172312487105707969973,66492696112395960160789870168192387765,725650962250974012298622995498798267663977653,279831765576365123976639844511406032549315153077,16533026415601473208341308040098000734901,16679345675730287505892228529153082198965,368319545659952988081555302353318842412466114229,3007437513686164960004764392658782689233589,4269893881199022799321571223612599078816949] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w341 : Certified 382613444 (27*(2*3195984299^181)/10) :=
  ⟨addBlock w340.bound [47522008020820836959288689347928976768870867865013,1439619393387729501615917561165884679458065589,984015349126616976365743861074357,1633053061078838921298009725405621,11064582192408568988170703146291825675189,6506745936565307598258505653,660298036162251315658189693847989,418426511546166017201735922006952629,47556261443114963485087989507797732461184014814645,128291413318046244044500338159378566069,65829990711657594243546915794930305717,335147577747268143431439837261400757] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w342 : Certified 382613444 (27*(2*3396111353^181)/10) :=
  ⟨addBlock w341.bound [984015414410972416584928100420021,1055162333133823612825614347471285,11064521117706229593271208214040523246517,12352708983600071327073262845002117956631915633905077,12197723363011629242553448698416463610329860571074741,7726608823571444471738310003125,65153167931208196421917511297771834293,109162544257868195617300795652770229,12352652549951788117814583456324785426228546611777205,3210931578153671501913392218121438908002559558875811765,420982569282397108393729378765703861,65828286681147813300545950974279617461] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w343 : Certified 382613444 (27*(2*3608807903^181)/10) :=
  ⟨addBlock w342.bound [368855382825269645507031666764329755544456373,185632973181830530239517781881341877895854493109,4226371527125223362617943411708971618471093,4357681331878141687185118658410187163372469,3116672086128126505614315896036154149382324430645301429,1093088750240090242759027266394869554175872437,16851989546279642006467246230618322176949,584580007290782882571939820567595957,5626235337503042862717448983968602819988405,23958241720014462523203597903466924725,3051036346010993729815651583099469182602421,94324103281521737808973171643107882731926239120821] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w344 : Certified 382613444 (27*(2*3834793871^181)/10) :=
  ⟨addBlock w343.bound [9809666745800087605817597806410448789114293,5663666613201539079089652184950070208695477,16517025636367452535862823458850848836533,4234480589624918692179772896388568861838261,2834569731765762590837299551109496349199541,4694774770453844340804079476127686488005489025593184437,47613097505788378628443105911291709675545343495861,12215260668513080020236651711968473350800614250319797,24325273375003151892985433683163775517365428946276021,5620110389755063857382557783721390552583349,1349260904075635905909122967472565,5631679907305980050351675897232328682179509] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w345 : Certified 382613444 (27*(2*4074959711^181)/10) :=
  ⟨addBlock w344.bound [71031377599387486235774230165379159478843887652533,21953556374107712944241003276403990137781,87126843109580107399103701860160703413,1093086682732359519986758706386253766267309237,107698723428433975872089148600382852021,23294277552110555248058400809363245749,368542575574964811157486749239100529184380226997,1483524655310954173620049440678410990266813877,5623513131453146289801296182474939474578869,418751028898180800073299799531260597,1438748982223095056462335129514698294876769717,47578849001597679098069460905819595654205880340405] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w346 : Certified 382613444 (27*(2*4330187189^181)/10) :=
  ⟨addBlock w345.bound [94346938198104055657339833663421099267259096043189,1192475009136090174853325955294956826135069493116328284341,1449898611281181491677753805159838813533310389,64602660456356238549485582752991611829,11577666832950947901008055859647789992629,77961727737320882494340267334131189893935906907985562127765941,740807828080495542170384950430133,24138350124994663666227807232761598839232366186165,150898673836385696515344820147998493877,1461572346083312941147260907076659469536791733,130295599338145578618215885049493392309,379488693698797843341842445563421601546309045] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w347 : Certified 382613444 (27*(2*4601420441^181)/10) :=
  ⟨addBlock w346.bound [277110040025631988879583752119739681823199268533,86431116524221953169444899409593437109,6366669451584840435025399140918398785289804212146101,4226321925712219499182649787913215467261109,17710661085855775955958020698090017983413,11064531492321545067826395899498243230645,168960974484943310678778191287093941,24195787467783824912172934809009635014545519742389,299856277454417633922469672213300065564742717109,185768083587829847784275666345637991355963870645,334984836997044695618995886529907381,16851979193374201472763441990098245061557] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w348 : Certified 382613444 (27*(2*4889780201^181)/10) :=
  ⟨addBlock w347.bound [4002907014520329079718336596149,2835920227043596967302101703984427575741877,69151477405600155412389512547734588085,11747888454559191439239052094185629223861,65236160752811031153338012172206017461,11577769916474582267572246214185241349045,254510732279482798753822130214603189,94291820569350682538433877141107703807298177973,11237320432006522085516877057477609982901,1081937018546689915667306484335108709383081397,6188275131168079258419112097827637792578194020700085,65859195186917729673347524027443252149] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w349 : Certified 382613444 (27*(2*5195818709^181)/10) :=
  ⟨addBlock w348.bound [16517367119334177561273212722535627951029,1093089430804777167868274035326742383122779573,64488672114191191350634121760418105781,16851989546277207224812145749163538975669,48252758839531440669979276137774800955580055882933,71637175638234041979536374771177261826309138878133,984028432121800233832107761404341,11072640634117047416843261780834782218933,1482377024376138759743083402446060217633973,86420691201114089570614739701229882293,1494483293430576645813,11234726008625639326956347407201318800053] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w350 : Certified 382613444 (27*(2*5521251083^181)/10) :=
  ⟨addBlock w349.bound [11088478062143370549691461196075153951413,22466669168830156535690575014363231226805,1449898595441176644433800875533466572028841653,12180340321803741722753015844132280644507828306120629,1643195515522737563496405651098037,2832520061953185934472896179743223374613685,1082463139184146862434096999725524656220605877,3118168663804742469142375419499751314162790265573281461,21953566192822972433273184494897460743093,27443267427962852401518761966489649220533,11234895162798952597018475770877650996149,5620147393515904878655361295703540959925] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w351 : Certified 382613444 (27*(2*5867057393^181)/10) :=
  ⟨addBlock w350.bound [503774888051317387951640971764763317,6179423167745844315328952036398841260072568861691573,88424964068667701698972412348126530485,1082463227993770617225322159110032414412049589,21953566311215848043650941495948543462581,27741014378745832335909914474139138591669,97149103545092656641323326464294080522337062581,171430353876821843772251421431106229,107117186495925456841892280652893850549,418061428180479151182753991316147125,418063333437907481400073890285554357,690079541182900085955859619187125] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w352 : Certified 382613444 (27*(2*6234577049^181)/10) :=
  ⟨addBlock w351.bound [4314157173499068125964211422340505562582197,5620147394413119390635236609117370124981,87126843262922678057056432557127174837,85807999856112832674037735637857668021,984034555659189695106146808564149,65153046142230633115806589238417099701,254504718403356123375111136585517493,11407555391187175562541961890865191783605,797298965795167872069852448911956805422262009210824888245,2322812822086696036394602798058165,3923739286456541623428898949301,12542647750793317833092324902591861326235649177751477] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w353 : Certified 382613444 (27*(2*6625174271^181)/10) :=
  ⟨addBlock w352.bound [725649171390172132930437250317667957551599029,1093105105019804873305412749237201633534217653,19958202301131298172951403720889389362252300724942670537178288309,94381192144052322257657308458863228166452968492469,22123759784598307992166673736009679309749,17362465334637704474792765199522918763445,11120483064046576882750592335476151880373,64488469544491827668416369290933504949,368328447746761208714902286015349679761067189,5191307973039535871904567330997,797286984470154279869872613497919377602557616338097213365,1440316251696911478344183139310610440127843765] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w354 : Certified 382613444 (27*(2*2147852909^191)/10) :=
  ⟨addBlock w353.bound [6458975300273708354945423837621,1613662287801455351278532736317335232777397,797880006220424873078075421964926900859426012005502357685,4229716719037428274135272181477616907259061,257141270158154703833619739995474613,11064756170157478032996836536688238332853,24930501549721634833303931061,188531469551202819352922523116664448662551465653,1081945655782535564354472367222804878275054773,1438748261158446049168611389906891010792689077,460064810723235517853663614759161019060796460469,65153286121403248617484707302962956991] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w355 : Certified 382613444 (27*(2*2275079657^191)/10) :=
  ⟨addBlock w354.bound [2920369786299337588732200526271957993065407,24147004783787554221557599596726885636752056078765759,22048126148229667758422210496820218815,185857286555642579573169329282008572991788879295,254544646737131523288615459410479807,276979888828590527347395474593108676023214345663,11235046206615693394358653536197941201855,669666585649059459853542820088511,1439619369547176777340462315843634446975831487,16852020740782204503428101919568590998463,15636270504433340854605776831,16852487996792280105153863583432025902015] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w356 : Certified 382613444 (27*(2*2410154267^191)/10) :=
  ⟨addBlock w355.bound [12165716977049263954737896528167700753595179813113535,5963093449294914463377717026769951591359,4488347268592569514204061231364931015871935,1482315298354686561030547205789880169728959,725128288246003954048678756037090433846152639,11235053122204295283265294560332419632319,984808235365969758673078836595391,86420697381941405658719148835494496959,176667492748620845538862090152512191,257262648085067577903311974341741247,16859954844035499954113410988182030584767,85756242320701837010201766414888536767] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w357 : Certified 382613444 (27*(2*2552917187^191)/10) :=
  ⟨addBlock w356.bound [71636841388772875703436219611659376488295508413631,169449322799550426242204001694714303,107023848420332494065450891011806530239,16517056788841348732536048526301282372543,4228358032961610510426031423161882551848127,4269869872222075275065273312589045134462143,185638417617294362548793482688916071204416458175,64488471282414562282005258196351781823,1093103044062181840777289685769085947321846975,5114555464201653465558557067711,4228358084312002276621273019092611754167487,185634279103283762148595777301303172729206934975] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w358 : Certified 382613444 (27*(2*2159084429^193)/10) :=
  ⟨addBlock w357.bound [11104397946963253717450108836189136817087,64540394544226540349224649473824590527,4444782984111560108714200184138464245910463,181855967927886374225531575517645503,368988582128003151565792019409009209978357878463,12174543789697905050229082769165328695176576943197887,5623513130827243820575525771489706932636863,36300806324919874165613869501150835775085117229043903,88356555961415765985150517432617407,48252758839531440668790853709581766522796824661439,5838571535100167628678619502740492077698241,11234755437365872233273637969728252087233] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w359 : Certified 382613444 (27*(2*2285600123^193)/10) :=
  ⟨addBlock w358.bound [64644197875534806881689779165082749889,171429621593051972712532008686520769,725125114561010596118121076347388101444177345,7016629089380456589188794590721743202225345,5663666418622326091883387822303657925217217,94425581484310312861379236187399208894578756801,335187501396396891064330570863676097,103820521489595879322695645138172498988038758416291901673921,334984683372579327601173177103878593,174067849014996760030931173216029377,4269869824243045213100793720540137746009537,64488592041620573732931769481091550401] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w360 : Certified 382613444 (27*(2*2419798709^193)/10) :=
  ⟨addBlock w359.bound [4229716493912744278870810915511744370773185,3125610244851175464004682869950302888757425111609446337,16522330629346016436384492359425699154881,276975707970557038887239480787858543983752056257,16509048321244896952406412503883820239809,86420691202312031461765938275226159809,279830188738453925301755520397689684454121082305,1482377065914828776336663626499833188781249,16679252422005126535098161161631691901889,2579334141961097759802622937281,4234480581776334296007140111864714757213377,11234806447547398109733346000565252328129] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w361 : Certified 382613444 (27*(2*2561445839^193)/10) :=
  ⟨addBlock w360.bound [24195428020826999543770962723160121267586039745985,109692565403514920738726403041524124609,6381586980965406750305890273729,64540397239840512538668262035567741889,64489816240039649752125098163323472577,1104411325019395013430740893007842965269187521,2876076290915369200133515170788265016626369,342935379981411172641358262163016385,2615807830460563205599334566081,1526613773655117340769073037725519252360129,254504240366881139127188912707668673,43272746731196551551057435387918879425] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w362 : Certified 382613444 (27*(2*2711593691^193)/10) :=
  ⟨addBlock w361.bound [86431075317623908539644338488969202625,25287804375533735685615029738582117057,368720959118637498528841458400158325921732693697,185768436278486959408917032618345694087437814977,21961541559049531889263490372964020587457,1081936299501864347501800092343963203716713665,17192292357875496898858401131197542632129,1461223192446152008028257915117074178636844481,254504077113831665401297824323406273,118404580548994757797763415670347395451347417108161,171431610502057796794734914720303809,368319547705985576834764977542721193182964813249] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w363 : Certified 382613444 (27*(2*2870699453^193)/10) :=
  ⟨addBlock w362.bound [3846907669728781855139598633409,6813874654728683531883760911391643208385,97146315952359157598271540668011977409705872577,3883535322926302955439987689665,39356336188984060606744513,276976927018844253196382613497392471894646918849,2876171826256908396213081101391722040331201,1082808153434350575639218599888795091799051713,725125114561134049992018419693360212729073089,22619624236209411577852729249449446337,5111808351837863047478577345,2876111862874992497788296567360670656171201] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w364 : Certified 382613444 (27*(2*3038890511^193)/10) :=
  ⟨addBlock w363.bound [185854857113152736020719587603204660899509898689,1797650843261820750357863440518182416708472513,2832541412595625014265680087010883486420161,64540331567151652115374654563965274817,16522392340719291579163453886549001177793,22123696868242008011354494083686585797569,107688379703405025372350815761320315841,3845698355733611706828043126977,5620396623753991221046727455685028416449,18210340039879796984642435338779363972576063757947073,11064593799880121573513785993209809669057,71031377514319653469049245063237634287726194789825] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w365 : Certified 382613444 (27*(2*3217063403^193)/10) :=
  ⟨addBlock w364.bound [25073154796848240441888016577,5620110254779266536233604863259141454105793,27072759360318704733570120882752530964060727610817,279831422747196995865900968465575252970969435585,1093090787640234522437050988412147398670486977,11064873544233451795661380975524836346561,65828043297338900995717155369475050177,5113319904161362219534646970817,770422822680710467422124181988580515560361409,368319554324881496520520846367038910280196361665,107137955193099802557576019330500201409,6179379651543630585255803656367243508241460069797662401] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w366 : Certified 382613444 (27*(2*2180960741^197)/10) :=
  ⟨addBlock w365.bound [4082142617613915176278636169409,1461223192446192556081472729728344578836204993,262333097305397594191043635023383233,418223686226612435013141748710968257,405412983430849679670243116167272082363326934210836465258945,2835956477044940713207616282577357115296705,5963257006629428096271877316260759276481,4229038649042996741551118582886158864288961,7188811955819150570223128831914833995697349,747600042461564647640375576842532917307575493,2920389070489870797112057900526585589861573,107771415569569241964319104271194590149] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w367 : Certified 382613444 (27*(2*2306162021^197)/10) :=
  ⟨addBlock w366.bound [2834596676886406013339990924358541840813253,18152085843018957341740411158956182284946327395045317,1442181211532577180199704347716088033119173,107075647627068981732240306124702550981,12166049179218951122154036887998775944851828625968837,43885521268161850183923176801066486469,16679315658794369032484360265273786567621,679949459027596129196777577973957,94289803695683812568115068202370322363724415307461,27568214696990503051936258100030033562821,4357662727917714892865684206521480594918341,1093086709168918541782263461140081347403386053] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w368 : Certified 382613444 (27*(2*2438566463^197)/10) :=
  ⟨addBlock w367.bound [710369770634307018431473354607045,107065263541558889630035112098633943749,87760303484618103192285553597344713669,85756117943189303477613721414315346885,2876089858194483537441960744000459435871173,67821890668473272859371959245140593349,43885962685819366210958274995797298117,65828042293192100103095784749695961797,5620399260623831851174209539217895590853,798250979169868535247983790746232128279861600658249813701,66493025710996147430490850496055282629,797861898951554593400419348837680872157523916413819097029] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w369 : Certified 382613444 (27*(2*2578597163^197)/10) :=
  ⟨addBlock w368.bound [11266563763083416618239077735411157502917,1318677580882725349192837713824453,342813684890463506821447285351451333,252110767492925152303395146329426629,337581000795779912767909022671636933,64488714924954047207177072662742239941,65828164511328357502551173389086165701,3883433871044570743513239718341,725656584437794341483316820499143965466758085,16852021015068862640590268621342938303429,18166494298929584342821520474303498464582172673117893,2832533356706484233788926093444674033093829] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w370 : Certified 382613444 (27*(2*2191693859^199)/10) :=
  ⟨addBlock w369.bound [769904011185062397096132708613564784251964613,254706906161534320120465541777787589,5963251773926782904818854884329879833541,16530305546551125646848108975703982410949,1633529675116510825410313202108869,2834633534546659725632296470934029406506181,1081936310135687992071468884370331229820488901,47579153342831911483720356054953503787774378446535,5709944851730354545048878214402513013509319,185632885389675632416474221332367526358623915463,11407462254520724569847637621800803437767,12165910981413843692466342526193098420446446926368711] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w371 : Certified 382613444 (27*(2*2316201491^199)/10) :=
  ⟨addBlock w370.bound [262338950105008871888575364545317319,1581920400365437863529004679883685946745610510481840541639,199950490652666317771966391844585935856720743623,4226313992165938909423691941302873277270983,252110778850230747762203405187222215,11234886928299702135203396221756164082631,984023393648871352387146124954055,4228363382682283526461058980706529139822023,4314122544022863874730678531404275947867079,7646761700669330799128666900935,188488739780112648404287459531958518507442605511,4229035988115715362763092954361930074622919] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w372 : Certified 382613444 (27*(2*2447770667^199)/10) :=
  ⟨addBlock w371.bound [5266536689507239056221079751,65828895501762377218701457390004144839,11064957595160899762364598530932279020743,65849095641274235716228722107747994311,984015339379615977444271092599239,88424917319141171310858315475430214599,66494523581756458678839755191136357063,984500656999459913768351571970503,3118127173735735166097783410311711338448540184216014791,259737591839705254310036940241046215,48252682827720363681215987362790360882994240884423,1082461116498923853489611636953421487233109703] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w373 : Certified 382613444 (27*(2*2586928079^199)/10) :=
  ⟨addBlock w372.bound [5660104717788604915825994423380213566151,48252758839486246795120305148655457534734523108807,186122476949886907424793426459674638197258128839,107241801137714929629240307218736024519,16509037896083292414711184450927761230791,27398073513530424903724880822856520108999,85756076734125079365348425072433105863,16509183135131428651734578385775192247239,1004466115297242114879547185236423,277154102516971931495606866197593556047740734919,259737427792703340571491277795428807,1083853487424928109993149212482866738566204871] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w374 : Certified 382613444 (27*(2*2733794051^199)/10) :=
  ⟨addBlock w373.bound [659996380896633384359138355907015,27741014579669216468564681088802947926983,19966652691372105497959008455,70905779709872609560769808902734859225018563366343,4269888566883834302093567995214179163376583,405937969718392901586698072512450943765976347082901229767,186122471500053222410353781423313352937847328199,460421622649075690977699754552201392811222699719,276975696547244317151978448971210921342144154567,64520356751576644561831945642044099527,3923657505941167921982214310343,94289803514660245293254267522069643338493775908551] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w375 : Certified 382613444 (27*(2*2889342917^199)/10) :=
  ⟨addBlock w374.bound [71636577917621503452641962644804429352686504841159,371174219400240152554904915847028256365989268935,87884918921500577258128113737487289031,27419341282677328978601143615727437155527,11065020227241753344313974598433069796551,736284150409177108486013834375303539237260487,747602105422776834434691847216791946836511943,43522099783376308886720873079378873287,736283016572216969499381444175765417912110535,43221068260036265706865490441919204039,65828083862177441628501059219661195975,171428293436866962722475691018226375] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w376 : Certified 382613444 (27*(2*3053293697^199)/10) :=
  ⟨addBlock w375.bound [43885683570761716627539198700670880711,340217702320909386065646644299500231,1081945663830325409742243874978190452463570375,27568214737398037945296320100921022418119,726701793640016239574763494510786063302069703,809546981029996474620293035351485698683619637773149212615,5790454730306285106960567765200724495303,4229780521981067493991806715319829092437447,1093087376506661619322893877201397095018073287,47579244877256250215458958838494076847513135156935,1449898595143522221559249332725995076927819207,12088087746790877336857899753843453004743] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w377 : Certified 382613444 (27*(2*3226707989^199)/10) :=
  ⟨addBlock w376.bound [279830191932742069895603576793521384857749097927,747608872517553199827543551206928014703267015,4229774973829332495928041476121570894351559,24918412404084514203869317319,2876110450573511884818555906454323211865287,6743645574784943248828073740334694180512704701599431,1318701198919140741765623163979975,5270535795248285226055965935815,7017312345036448868061507588296280164732359,5266539345841204817168632007,1309009992131015808219133227633095,20123812932689983078428510151] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w378 : Certified 382613444 (27*(2*3410114867^199)/10) :=
  ⟨addBlock w377.bound [4316148214786144118296822888610724397780167,1633052468365953732636615639239111,11064562330929391873642346204217567939527,337580987193688461020897165376948935,259737110920221161485120537604328135,12542798526039210626504414063804846094794003493359303,24241100817776146532690576334325011646518874148295,4226316422183844870247659389534513926048967,70905779753428809104036017223696294213238664662727,1093096560072484249222834018711948904565247431,725138747123253904644564162193909428833684679,659515508140434580200370299931079] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w379 : Certified 382613444 (27*(2*3603652511^199)/10) :=
  ⟨addBlock w378.bound [984807628334092593796769784990151,4229036159779677928581479386454752023350471,725125114561537835401176121430569606791761095,43885638205556785295755894799106509511,259737094207803960423472107659528903,4314106828948152394864027804656636350893511,11064718090486184913404588068843037592519,65153207270466963979961570652551449543,64542464578661138607652669615267580871,2615896896663261933189036705991,984034645925176415679038581311943,11077814360444709143151606781699566537927] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w380 : Certified 382613444 (27*(2*3808450427^199)/10) :=
  ⟨addBlock w379.bound [335147573424728619212625128685505223,1683917548269877229229247398480583,11234889565014826867550844397446776294343,279830207113069442315610618437485430476268178887,16517075680147708860468557764917149109191,128955986748728293602719321263898692551,4228354040419501555735431752684966454693063,368321979978202472167760120590627226941459911,1483523940795362803799471680675098490489212615,690080739143425937235755577706951,4226316401088079588537349300756555662560455,24138224923688188739065051285434887311634923876847815] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w381 : Certified 382613444 (27*(2*4024723691^199)/10) :=
  ⟨addBlock w380.bound [47521753601732191873841202189463445015749813538503,188487340577873480125669732547760250996119637191,5790452174724513758388035254366649387975,71637141316684414473833175723573473658332328955335,736289719884617333473638924166490964855950535,2834617269536204606789714210249206286453959,11072731862331998142525304901584312536007,334985791369023408675406190574635719,2832553653378121905468694638934401403522247,79213180980614038540715975,252111404009941142701347343046609607,276975695416045309285939820376444395021974572743] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w382 : Certified 382613444 (27*(2*4253511869^199)/10) :=
  ⟨addBlock w381.bound [70906758459620820034423036643463954945835845226183,4226313670933294648249344861236717716442567,368839046921594540898591112866461012336381127,71145826327708333017044836620335922932164480798663,736283634175119488611498410395494678654160071,86420690898436522150068352538224036807,7101702338724581182526448062743436310416839,204349582457945141101026277859701600725933432450791370461639,254505201855199249930154929883122375,725667298015316972803260680588077480942570951,368322152450323647944467476919139867131186119,48252780786681223082771684272550873641868154047687] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w383 : Certified 382613444 (27*(2*4495073861^199)/10) :=
  ⟨addBlock w382.bound [276975702161883503100915015764568458315925097927,279830725848909503115637639873594766018491780551,5620134337419262396749801675359751792561351,4314114643557770304785667945696419184446663,11407525648077999955109552898618487147207,374073137280403080713925072845617239074448149959,17192304031185362327567544225918276013255,44561317804662697531987077920133942215,462517892729883037721048730699904120978219143111,64488428974568526073499426283124886471,420657572876583625812478602200943559,307676555818977133652422295356220027611092954043087589675463] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w384 : Certified 382613444 (27*(2*4750379009^199)/10) :=
  ⟨addBlock w383.bound [1442138738932874733067379573112418954054343,47624522318838596171470905016474735948271808220871,1449898613970009679823124715896492829335555527,11747744642357888237628919632905408416711,21966860174398704978168974036837245586631,2835978398923235909419297158002346673900743,1663634512452649013807015496059591,16679179532535459515854868707168712330183,11234720781463282954461278880476184120263,18178186635199344551789425876054309760051369994424263,117776592781798215159668805257246852275238159716295,101646353370520960698055] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w385 : Certified 382613444 (27*(2*5020202507^199)/10) :=
  ⟨addBlock w384.bound [5631690645280433320724026091186986431483079,1093091515003119669131402038593149887786061255,254504720842349290291966264065067719,191387827818933873412884709218812414338399407815,4314109313716298023090026876673336558423239,3923715278210586726609216145607,1643196134540193752510450829953479,251907925024848756137397099550804679,1438748222758956278846278672361960180789087431,1482398312793256876911815639528957318204615,47522018643933832455951309041388522853289075346887,16509069901725617919259751176187400096967] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w386 : Certified 382613444 (27*(2*5305389671^199)/10) :=
  ⟨addBlock w385.bound [420982091427851952585946496672664263,47578847605078855683340247951661997971383549104071,11088987209729272902457118263375421180871,254504232530779625700725432469490375,728095720479104339102462884027084114824990151,85808163067963960896318016568366009287,2832575606405742154300917173639210460974279,1328976615801112992221347894856135,1570169864657780382940319194761926119591111,94426821731264613971468123972167806926705989979847,61080218614825545917859783,5628277032111445903489507526692573219851463] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w387 : Certified 382613444 (27*(2*5606829881^199)/10) :=
  ⟨addBlock w386.bound [16262494088210895597305923527,43221348703296752688894728905532836551,94780999648063040777461915991123917751061122247,8411106217797516653824776409808601593613767,3134589436879389569071511856167243111947442798437797831,1318675184814126702099793413867975,21953555647866014269414758361550893550535,985441456132117064341874417207751,11407711495386503164409028796025095392455,18163571143236829407248977486375342188217644168056775,12352708985036743407781893709936132033645452383817159,16859954495195442974005856069975111306439] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w388 : Certified 382613444 (27*(2*5925331901^199)/10) :=
  ⟨addBlock w387.bound [984809552875375402772307414419911,15015111054204804786335713479,2834638537101416777150846448172954754944199,259818707363925231664340512190040775,1226573785053180199593097057330315433756685810897625878727,65153165122633157834682423787785095879,1798173514352357841475107859791137585104620999,8411106228181142886653693086063876946857159,43885962688805191072236035951721384647,1309326189192293106552859725072839,2835922888096372142902767563380531084856519,24325261912422164210731781494317011985591313679978439] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w389 : Certified 382613444 (27*(2*6262147361^199)/10) :=
  ⟨addBlock w388.bound [2832553674348980133795303410990822956403911,108363337409550647299716324150657485511,12165672731663854588082910005448608725433082564120519,429697575460018814641213944276783495544482111652144419015,97149059988970625689310402906603715194973261255,368844491266233131836202406429154271159061703,5663690438188385800953907088086223782349767,379493968075154890149748863310749870958513607,2576275564286048312258095155399,7013906829848384349474650744129374868278471,16509111322248592019741927143953343646919,5797057086659856318392484990214844773633223] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w390 : Certified 382613444 (27*(2*6617706629^199)/10) :=
  ⟨addBlock w389.bound [11072568213956269195303762176484720708295,27741014458459262446242401733630256549063,22493222207970715604133235841401534221255,20121508972148884021128136647,16517211328403004511443221073190710217671,1093086710550067445908328581264006963764202439,821994260743795674576696046088641128010159879813092151495,64583394482479295417602394680773380807,279830201009886740592148291840597176183284895175,47522721983079353574464987267105888011767968370119,2876131063988446293047028480337869938166983,48252682780761477365087624975164809807619987279303] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w391 : Certified 382613444 (27*(2*6993619019^199)/10) :=
  ⟨addBlock w390.bound [2963890159558582767528445364885417289911495,758764519492979457289175086747646461832138183,85808040760126552926580717260459543495,1004456198002721418464797152709063,1093089498037252391082535249704205260355866055,1700775831364264010978276570064861019704263,282730329986354970288833380854443020395281845959,47522721808854719978591994932942000544238287785415,2920310420639700932911579662088956610547143,70940210668743404348493584383610640740933787651527,254506934126815654788087073643235783,1438752322542184777647651478859993792964136391] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w392 : Certified 382613444 (27*(2*7390877069^199)/10) :=
  ⟨addBlock w391.bound [107075647785561730701037875670955658183,6696642720407242397155569764551,24187883076525390143624826933556339835411522520420295,2963866324354442053857726805853038497827783,188487047386725371342636422561271955403076734663,94289803515842340148099072142748471088078053380039,2282881830606914884662771398937287,3116717301334140072861189742803099191237577491819991239,168956206764399788332683195926383047,259737577749670399557828553967602375,5620118292572937377028501743405898400730055,379483071065993305438400774929820128291130311] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w393 : Certified 382613444 (27*(2*7810839917^199)/10) :=
  ⟨addBlock w392.bound [10529853444490821725036021703,18716053849016311744202904553539340338696997519822279,5751459237945066886474006222012467157601735,168958113148538418519420738574420679,94291820577217591199332691309065914322691755463,68486498333064431280227937438793140935,1806710518403182551765177152516874573954878919,11234785931979801381656504194352134556359,18409103418308415697477901333353555245635935332929479,107023724833663604568569492492086479559,1444903470428325809652190542565093601250247,337581300431274788148242194119199431] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w394 : Certified 382613444 (27*(2*2252810999^211)/10) :=
  ⟨addBlock w393.bound [1093087389069037757381459198304156477841018067,276976230280064125639632720794778204909293604307,43221044628142959052446867345249864403,736282952104661471220936138894406623683611859,355437513354199443530619697301971,65153207598676750486801711208473627347,16679345667015280121723756708515116027091,5623515789270083534194133100044270196034771,86431075954296292767835342401920895699,5751459238489877182466294596830279234293203,2832517247930008565487105154229169462906067,4244705013437147895719604975312132236578003] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w395 : Certified 382613444 (27*(2*2373345899^211)/10) :=
  ⟨addBlock w394.bound [1581907473663131473605453044948185465695874366990389203,6379113688962579575207681001939,1438750282896523103924274818951960790843198675,5638485637609358134424635105454375492455635,64530089772986850176427573094938249939,1082469941191664900960846050726325835358997715,4042499729642519125818404571347,85756078169823602295695618484033489875,4163198619306096179364682860755,252031799758552369147954137905957331,6366669496184990974971136549573663425717707835510739,94289848640908015367670862848500502774762547908307] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w396 : Certified 382613444 (27*(2*2500206539^211)/10) :=
  ⟨addBlock w395.bound [13581947166598819456066028275685861792217313417710084875835609555,3845717634313373585513687484627,20031925684484880788100286675,16509173298954142788953338275881711111123,1339115988063187137640596341459411,16859954005840840418214017265318886706131,11234672736624895803811655311842318027731,282729299697428331299594760234806291344873950675,1526635030918295869827553525710632221871315,984017222071460052445456861563091,390813112773814517469588412351252751836450259,64489526223804779734030029347923757779] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w397 : Certified 382613444 (27*(2*2633915549^211)/10) :=
  ⟨addBlock w396.bound [25611971346149077651731151552207889603860554387155,460615995262558282778579,97149060669514751449890207736337481321766915539,2832533040585402779921690589006787431828435,16679210696453417461745840758119855754195,11407603693691178388152776995407283555283,4228374097948364148966292535388324074425555,2832519979363387939664486793202208676187347,1438748222627658336701826317183448032853036499,2920310090482651487457441157351179904289747,418062060755796305604728722343398099,279830714606747222668924031324560762338556710355] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w398 : Certified 382613444 (27*(2*2774832101^211)/10) :=
  ⟨addBlock w397.bound [370243724307566995324482343628445802606955475,46585392676203292199882661021087894227,185774016911808073439145776783854273693536947667,368319549811534361074676984482082885282524761811,19971058197032945122311874323720866234916589289657907373305697235,277198702909859758356690206211559165017085513427,4229716493913219651896601858052709873028307,47522008020820795341049976325536837609854143106771,335107341096395977593176449431702227,43885561953056369700691849284806314963,27343852632858031469043812945149772477495606965693636429811667,16679178958015156503560591268825589812179] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w399 : Certified 382613444 (27*(2*2923333547^211)/10) :=
  ⟨addBlock w398.bound [797861679238389944522933893863630097712370475016528269779,1442159891956394244736306025231203600894931,279830366327452358314078843191943614751947951315,659508610703859282223444548061651,1093086709885455659285036128888183654064262355,986392206091155682975115463690707,23292978694588168939311304292414720467,30027332768008238964759005395,679958162764515779868786661853651,282729294260886340898600619325916282336017452755,4228358164786582091235396478835744564907219,2832519978753949478049193502468088066149587] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w400 : Certified 382613444 (27*(2*3079617809^211)/10) :=
  ⟨addBlock w399.bound [107023765386730273513842835539286100691,1081936381994480365616717528059750533000793555,1190367789585673309225220262016983054298201485488540553683,5620110338466984854824707852305859355282899,4269888495093510775842174791189816291167443,16679677648096129765523623176019161582547,107023726103171114859149666552797531091,984017196294324181390306773240275,5620230476445285711275270082156817091539,22618954124430568998081861411824274387,379488526215660289785180896851212743783812563,45226103608548719223754215028559383251] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w401 : Certified 382613444 (27*(2*3244393259^211)/10) :=
  ⟨addBlock w400.bound [337580843686937646271107915229891283,11577633303699961944110134656474244647891,1093260933076214818926541690870857598547725779,65184359954192515415236216650449357779,379477629205120803314951471819024387623947219,168834745761233512410462290898914003,171429412699057017062144393372699347,1014605488152374572227411984058835,3843838961188733418458277021907,64488429783421041512520036371988548307,277198700847593676686827489739136409710776880851,1438761168545568662476155428347424217038654675] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w402 : Certified 382613444 (27*(2*3417920861^211)/10) :=
  ⟨addBlock w401.bound [1442058489440494490561346885272952013831736787,186836095354380989860184253609836242624784043475,259858650615730935792856617128757971,79213851533073906042865363,1104933961597040676714451110932554249818279379,4650722191134317614618479444384302337704372099956805843,5191317871138848434557569796307,5963005144472907742312215795321402624723,2835956518588553887078542323334951130827731,97146273076366504750424590892531041386596077011,1450074872092283961278841582544346008878779859,5663666512428625878593882987438283135585491] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w403 : Certified 382613444 (27*(2*3600737729^211)/10) :=
  ⟨addBlock w402.bound [279830372143998848917032441214462873751202500051,277111602604919427598232465261923658486347009491,5111504212132202165835190438099,5664346984340494327984809891368003521678803,16679252016356317909457554776006653709523,747611675209830951309221590793156607234215379,43885563101245754736399428274328505043,3007456853269145370436888726590749679225811,24925713369721788848762063059,16554232111384867293896479664551858998227,12088275569574699268530659053518305692627,67821925068350864880905368562981080019] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w404 : Certified 382613444 (27*(2*3793348187^211)/10) :=
  ⟨addBlock w403.bound [2876163771138504105942088105520908456758227,18160695012948630568562002050475211169157223447728083,5111470276434198845431861152211,1438748922098954430284545261596321596390837715,4646884102114095639195394956331987532670786221879135955,1581930857015341351927289940291671981315137718834237395,64488431011450258136977647744022153939,22296496466776723348907577928123152534483,186124853988445980921013621526325279915978329299,18528992711932193246528574133454873361036877400706771,49726272778355272817382866378236632739353430003411,47522156319788218516110815573681096658201263017683] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w405 : Certified 382613444 (27*(2*3996301307^211)/10) :=
  ⟨addBlock w404.bound [171435888970331942915821411639429843,1438757104570015845215356286643228096338529747,100042583780670032068656571245914466002978540755,26603156177779080869212818820788264231495284780787032471703763,4357673577768649274688061114627202528120019,24918402740146719009768278227,374073157475127547737481199849750503438576062163,1318675774701304942550603266460115,21961667350312027377157031692071100025811,4357681417548631203094986461377713897934035,3114394407210144217800982684454516435585108883515444947,47522008020820795342320102805806303524171872014035] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w406 : Certified 382613444 (27*(2*4210079507^211)/10) :=
  ⟨addBlock w405.bound [736306134588555858690691985619186527668342227,7024115300695389310262275433049642995224019,21953566149098441839717450868723937643731,38630050076795881607850136597890741898451,337621896783288513975961720129129171,17022161295491067320873510722515649366739,16509037774508283992775557741948093533139,736277508251369163747569411473445213123841491,44560951136127155997512084361273215699,4232438784367134140616584681424969395801555,181854671188187650372126036552780243,64489164360805544576951345094932892371] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w407 : Certified 382613444 (27*(2*4435308341^211)/10) :=
  ⟨addBlock w406.bound [64665259409927192454206007568722496211,105751616087188948700287052712519083867026033875,1818557791864428016853054177787671654756715731,337580853500369400525281943850781395,47647395998901183335107114579486513174127160659667,48995318763823063240278159313083584507105717849555,27570873192908527975709088780398388382675,277118391924022008371443029612507357777115418067,11577744714878154463820224630106026871763,176665125807265730437392046390053587,174066296460852323147648721419176403,43885398384058459031220204522325347027] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w408 : Certified 382613444 (27*(2*4672499549^211)/10) :=
  ⟨addBlock w407.bound [5663669077728145204344975596059073047629267,1318675711827719318872298713844179,252032950725068078201844604607072723,1663636376634882938480489264515539,2876109785958245725237857409671547517865171,50456308578697374315492948568914442901028816752339,43252182783630587841257080092238220243,185768042743341919921520536438948084000464768467,405554793253727545109284868344886192979717024698002247891,278179937646574464229716019149026010920018578899,5620240895894604523328214104798180870867,48253441050337593601909770420867606107732896976595] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w409 : Certified 382613444 (27*(2*4922464181^211)/10) :=
  ⟨addBlock w408.bound [725159164075653437366350837982471586686242259,3162292768716321763339944962442721269263439263693082323,16852487996636244826611511118890917891027,5663666418922517574804772151301463050227155,2876137102656143449985078284386841999772883,4982865702261700184794917617084897686960426603030580691,5622170642331184673551625577829109250723027,405548806998939377768131778520475311416769011128745136083,16852269920959227630992164649609938668499,24264293587587428720853899647868104474123352346323,27419341814307994396904856207265335413971,71636534711969375501078627588708538808000116887251] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w410 : Certified 382613444 (27*(2*5185823789^211)/10) :=
  ⟨addBlock w409.bound [5114555350620835116016508537043,11093906048952642711568163510358226308051,27408707377421680685850407820519668124627,11072506545135969141224722471266204453843,6366486763894304869006942505117391300239108224913107,285584781876609925389257697194122806745619041491,18152035968017611967415360415077369349315916959911635,736284799062334847203343958561668672627477715,6366760795435828356555367952430924679595178496954323,7686378218886765076216537221587,85911845631731740187756302416461368275,24869445733385263303250819660747348065649765977811] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w411 : Certified 382613444 (27*(2*5463461189^211)/10) :=
  ⟨addBlock w410.bound [6382215650204252529819833534931,64581894423495616889150754245086874323,277198882537774580747049615135931784642810940883,5620147401126605440704995051916249860819,48253084243856281800109468320308441504724706070227,48253115642749498104872841041468148912811279846611,47521798117511192341891628814149348050856930643411,86420691862754260680394621651679906515,18528946420162280439965680916328437895129026762837971,1014599893321563690514834147838419,21953555646128098854131918253530565512403,97146405106172426946359064901232207843387837651] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w412 : Certified 382613444 (27*(2*5755419767^211)/10) :=
  ⟨addBlock w411.bound [95020554339989121291455552931292644006548545539795,1450072820109676585675989226561509243178257619,11577910827803490619172986337953805438163,2656021059613538802331966572755,4269885906033875307918317489028099332836563,12729865472660814148764293804101227679692127869144787,16522341054820198411507274504403453152211,279830192102877898642739053994941899869652848083,88357947405763254879123516655733459,334982403990503276721334691367123,797298959926014310780193172540353648880412204524313841619,185767233210022921242813674402009846105988861395] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w413 : Certified 382613444 (27*(2*6063519701^211)/10) :=
  ⟨addBlock w412.bound [85808001127497238033278229860708060115,11283089394567750545669726533270706492869843,1308534512284440451842721443285459,1318675719076521029561104353659347,71636528681659397795643881321819890289673907933139,128955986590798911334472012535001582291,48252769478074155622813073138499732670785331203539,72378697122695800195168167704377878361576705691347,45225052768253619929291158861606882003,1439619393387283445701482394992478853819338195,994160964021358589061288337148371,128955986588934701903161288572989672659] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w414 : Certified 382613444 (27*(2*6387724481^211)/10) :=
  ⟨addBlock w413.bound [52314567723467531152804805971971026324171099934673598314516947,141057855912718736976084264363476468461939659575507,85756361792617722339241555813271669715,758769964010848108458645956496730942765862355,371174040391849384913544387442565473998020480467,86420690894722654808676863172810050515,64519628386189583172440627652451437523,11234786013267896120626923694223612251091,18362336209465307178959727726317652621387247719092179,1104414049285091207377767264004810642305912019,1629844726331210624217006509553338790786766581026328275,11928518656584817994210479270629921197011] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w415 : Certified 382613444 (27*(2*6729392717^211)/10) :=
  ⟨addBlock w414.bound [6181624423861272406905346896695162101170330068582207187,128291373067668661579855475135923293139,846514166025042373847588536184387137801584571991256666579,12542637752557767293755473628006854027106101374554067,27406059305734785839606162475044013411283,1449898631680833662303394683428431028127600083,279830188759171147971358915698384429418862677459,16517077029458170900450519176208877554643,335187659802172675574346334855957459,2876110481724498549574930259997628514634963,7017309642887597738334897092386199026470099,254545753037752160746541334978693843] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w416 : Certified 382613444 (27*(2*7089327911^211)/10) :=
  ⟨addBlock w415.bound [87095689320506217240998089891817917651,340217726443005252502544456081017555,24446980427892632009339486049098025697142427160275,12352960812281522615642334250709564950532287224942291,4228358255692646005184540213588892578024659,1083504357716504147325344782944327904942296531,70940078256006632191820179994459919079051119890131,17197650808233654746668214040352493472723,747603428238182250670214235610720670607019475,6275905834652543848406740431956354542209506013383954643,1581954984277946195979167540616637271054812816457011155,252394703494885410451318363346635475] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w417 : Certified 382613444 (27*(2*2197556279^223)/10) :=
  ⟨addBlock w416.bound [11234860256850602255744480887692110269651,52250722139770722318478221378510599456273217182692303387824851,6556573722181835765079676489410612895758990795673299,47523078098101523243631600015141226838976204312275,3114449085046956490150095623734066625398516323002814163,27344640718670242125635407757725284126086376159076502680834515,669638036865867895780514690042335,1082812244016293218015990206775791800027122911,4228358094812259821719913135617937655008223,18166575261595308225600062536010616363586733782536159,10839387319680365001515141087,2835984113226402403830278349244974433111263] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w418 : Certified 382613444 (27*(2*2308679561^223)/10) :=
  ⟨addBlock w417.bound [24869802719483305940892327270044132217381025811935,64540351943497209319442018680038689759,1581931599144161617657336192511672395248530554532204255,2832517242534882347461514625241856965544927,5707903219803832411520093506463758008257759,65153288368540127088898450237414116319,337581308425096277155334436296657631,3162302433736705938729187642944310281487428895382507231,16522331391757667321463089430388267354847,12352706350717775155511436654297436952541121672187615,2832567747884904486232370090264765403040991,7732798552286949789909559085535] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w419 : Certified 382613444 (27*(2*2425316969^223)/10) :=
  ⟨addBlock w418.bound [1081936336569734510874876691510015091631131871,185634109133663261858336358211864286149948018143,64488958433323260992848224222692051679,65828205859605192178788323184741649375,96181921608342093986189961531820511,4234480540196616357079954593810035436096735,27741014335329615281747013283812102704351,48252638179289459960181498064806627397492954172639,2832533356706484306326872338674499759312095,107688338657644800025218770030788545503,1629867391023714936174795063783187733797906276080226271,1004460059439255968105576632879583] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w420 : Certified 382613444 (27*(2*2547930629^223)/10) :=
  ⟨addBlock w419.bound [7101699701363552888310568776881340539538655,5389385312801902122623426431199,47556641068127849142855006463095173856376908091103,48995295072739045192774295288520203373232347483871,4694771573777004379412147522307543956795423553045466847,181853472891307446960684846321175007,279830894288692434433691118097229713446075698655,2876089183530525066635465047487417401150431,1806710537106066744520808134310999788616355551,17192292672720326493555235411232867814111,413097694609309772124718123044149301738802143,254545750972788550850332249289066975] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w421 : Certified 382613444 (27*(2*2676734381^223)/10) :=
  ⟨addBlock w420.bound [21953566676221234504886021899149017549791,44560925545720631561694095527797525215,418061428821142306168546838920628959,168834660962361035534685141121042911,11064583749153257460251260781327532624863,64540911825242609248829313962526575327,107023724842329155290957376559750908639,16679179321670565973597548397903033470175,176660203755261423190539337824799455,185634371659962969962570666797930892745750285791,71648082314551031869885429396554291881409070436063,16679179836609370527159174420327674744031] (by decide +kernel)⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private def w422 : Certified 382613444 (27*(2*2709905141^223)/10) :=
  ⟨addBlock w421.bound [984022774063760155619931133642975,11582930410039492305404066789741163383775,11234661661798574391241889714054489246687] (by decide +kernel)⟩
theorem grid : Range 382613444 finalEndpoint :=
  w422.bound.join saved_interval (by decide +kernel)
end Gap287.Jump

theorem OMA.solution : OMA.R_Erdos287_erdos_287_R3.H1 := by
  intro k hk s hm hf hs hu
  by_cases hlo : s ⟨k-1,by omega⟩ ≤ 382613443
  · exact LtsPrefix.bound k hk s hm hf hs hlo
  · exact Gap287.Jump.grid _ (Nat.lt_of_not_le hlo) hu k hk s hm hf hs rfl
