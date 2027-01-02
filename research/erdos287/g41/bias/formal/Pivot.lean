import Mathlib.Data.Nat.Factors
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic

/-! A unique last survivor in one group of integer values. -/
noncomputable section
namespace Gap287.G41.Pivot
open Finset
open scoped Classical

variable {α : Type*}

/-- The threshold is the integer part of the sieve cutoff. Distinct labels
need only avoid shared prime factors above this threshold. -/
structure Window (s : Finset α) (v : α → ℕ) (mark : ℕ) : Prop where
  size : ∀ i ∈ s, 1 < v i ∧ mark < v i
  width : ∀ i ∈ s, ∀ j ∈ s, v i < (v j)^2
  apart : ∀ i ∈ s, ∀ j ∈ s, j ≠ i → ∀ p : ℕ, p.Prime → mark < p →
    p ∣ v i → p ∣ v j → False

def pool (s : Finset α) (v : α → ℕ) (mark : ℕ) :=
  s.filter fun i => mark < (v i).minFac

/-- Every competing label has a strictly smaller prime divisor. -/
def last (s : Finset α) (v : α → ℕ) (mark : ℕ) :=
  (pool s v mark).filter fun i =>
    ∀ j ∈ s, j ≠ i → ∃ p : ℕ, p.Prime ∧ p ∣ v j ∧ p < (v i).minFac

def factors (n : ℕ) := n.primeFactorsList.length

def term (s : Finset α) (v : α → ℕ) (mark : ℕ) (test : ℕ → Prop) (z : ℝ) :=
  ∑ i ∈ last s v mark, if test (factors (v i)) then z else 0

variable {s : Finset α} {v : α → ℕ} {mark : ℕ} (w : Window s v mark)
include w

theorem pool_iff {i : α} (hi : i ∈ s) :
    i ∈ pool s v mark ↔ ∀ p : ℕ, p.Prime → p ∣ v i → mark < p := by
  rw [pool, mem_filter, and_iff_right hi]
  constructor
  · exact fun h p pp dv => h.trans_le (Nat.minFac_le_of_dvd pp.two_le dv)
  intro h
  exact h _ (Nat.minFac_prime (w.size i hi).1.ne') (Nat.minFac_dvd _)

theorem last_iff (i : α) : i ∈ last s v mark ↔
    i ∈ pool s v mark ∧ ∀ j ∈ s, j ≠ i → (v j).minFac < (v i).minFac := by
  rw [last, mem_filter]
  apply and_congr_right
  intro _
  constructor
  · intro h j hj ne
    obtain ⟨p,pp,dv,lt⟩ := h j hj ne
    exact lt_of_le_of_lt (Nat.minFac_le_of_dvd pp.two_le dv) lt
  intro h j hj ne
  exact ⟨_, Nat.minFac_prime (w.size j hj).1.ne', Nat.minFac_dvd _, h j hj ne⟩

theorem unique_last (hne : (pool s v mark).Nonempty) :
    ∃ i, i ∈ last s v mark ∧ last s v mark = {i} := by
  obtain ⟨i,hi,top⟩ := exists_max_image (pool s v mark) (fun j => (v j).minFac) hne
  obtain ⟨si,large⟩ := mem_filter.mp hi
  have win : i ∈ last s v mark := by
    apply (last_iff w i).mpr
    refine ⟨hi, ?_⟩
    intro j sj ne
    by_cases h : mark < (v j).minFac
    · refine lt_of_le_of_ne (top j (mem_filter.mpr ⟨sj,h⟩)) ?_
      intro eq
      exact w.apart i si j sj ne _ (Nat.minFac_prime (w.size i si).1.ne') large
        (Nat.minFac_dvd _) (by rw [← eq]; exact Nat.minFac_dvd _)
    exact lt_of_le_of_lt (le_of_not_gt h) large
  refine ⟨i, win, ?_⟩
  ext j
  rw [mem_singleton]
  constructor
  · intro hj
    by_contra ne
    obtain ⟨pj,less⟩ := (last_iff w j).mp hj
    exact (less i si (Ne.symm ne)).not_ge (top j pj)
  rintro rfl
  exact win

/-- The size comparison forces a prime to outrank every composite. -/
theorem last_prime {i : α} (hi : i ∈ last s v mark) :
    (v i).Prime ↔ ∃ j ∈ s, (v j).Prime := by
  obtain ⟨pi,less⟩ := (last_iff w i).mp hi
  have si := (mem_filter.mp pi).1
  refine ⟨fun hp => ⟨i,si,hp⟩, ?_⟩
  rintro ⟨j,sj,hj⟩
  by_contra bad
  have ne : j ≠ i := fun eq => bad (eq ▸ hj)
  have below := less j sj ne
  rw [hj.minFac_eq] at below
  have sq := Nat.minFac_sq_le_self (lt_trans Nat.zero_lt_one (w.size i si).1) bad
  exact (w.width i si j sj).not_ge ((Nat.pow_le_pow_left below.le 2).trans sq)

omit w in
private theorem two_factors {n : ℕ} (hn : 1 < n) (h : ¬n.Prime) : 2 ≤ factors n := by
  have prod := Nat.prod_primeFactorsList (show n ≠ 0 by omega)
  unfold factors
  cases eq : n.primeFactorsList with
  | nil => exact ((Nat.primeFactorsList_ne_nil n).mpr hn eq).elim
  | cons p ps =>
    have pp : p.Prime := Nat.prime_of_mem_primeFactorsList (n := n) (by simp [eq])
    cases ps with
    | nil =>
      simp [eq] at prod
      exact (h (prod ▸ pp)).elim
    | cons q qs => simp

/-- An empty group contributes once. A group with a prime contributes
nothing, even if several of its labels are rough. The deficit may be signed. -/
theorem split (z : ℝ) (empty : pool s v mark = ∅ → z = 1) :
    (if (s.filter fun i => (v i).Prime).card = 0 then z else 0) =
    (if (pool s v mark).card = 0 then 1 else 0) +
      term s v mark (fun k => 9 ≤ k) z +
      term s v mark (fun k => 2 ≤ k ∧ k ≤ 8) z := by
  have no : (s.filter fun i => (v i).Prime).card = 0 ↔ ¬ ∃ i ∈ s, (v i).Prime := by
    simp [filter_eq_empty_iff]
  by_cases h : (pool s v mark).Nonempty
  · obtain ⟨i, hi, singleton⟩ := unique_last w h
    have guard : (s.filter fun j => (v j).Prime).card = 0 ↔ ¬ (v i).Prime :=
      no.trans (not_congr (last_prime w hi).symm)
    simp only [guard, if_neg (card_pos.mpr h).ne', term, singleton, sum_singleton, zero_add]
    by_cases pp : (v i).Prime
    · simp [pp, factors, Nat.primeFactorsList_prime pp]
    have si := (mem_filter.mp ((last_iff w i).mp hi).1).1
    have many := two_factors (w.size i si).1 pp
    by_cases long : 9 ≤ factors (v i)
    · simp [pp, long, show ¬ factors (v i) ≤ 8 by omega]
    simp [pp, long, many, show factors (v i) ≤ 8 by omega]
  have none := not_nonempty_iff_eq_empty.mp h
  have zero := no.mpr (by
    rintro ⟨i,si,hp⟩
    exact h ⟨i, mem_filter.mpr ⟨si, by rw [hp.minFac_eq]; exact (w.size i si).2⟩⟩)
  simp [zero, term, last, none, empty none]

#print axioms pool_iff
#print axioms unique_last
#print axioms last_prime
#print axioms split
end Gap287.G41.Pivot
