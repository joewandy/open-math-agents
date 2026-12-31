import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
open Finset

namespace Gap287.G40
set_option maxHeartbeats 1600000

noncomputable def mass (X : Finset ℕ) : ℝ := ∑ n ∈ X, 1 / (n : ℝ)

def grid (P : ℕ) (X : Finset ℕ) : Prop := ∃ z : ℕ, (P : ℝ) * mass X = z

def code (D : ℕ) (X : Finset ℕ) : ℕ := ∑ n ∈ X, D / n

/-- Denominators are the actual site labels. The two endpoints are mandatory. -/
structure Word (m N : ℕ) (X : Finset ℕ) : Prop where
  span : X ⊆ Icc m N
  first : m ∈ X
  last : N ∈ X
  hits : ∀ n, m ≤ n → n < N → n ∈ X ∨ n + 1 ∈ X

variable {D P Q m N : ℕ} {X Y : Finset ℕ}

theorem nonnegative (X : Finset ℕ) : 0 ≤ mass X := by
  exact sum_nonneg fun n _ => by positivity

theorem massUnion (h : Disjoint X Y) : mass (X ∪ Y) = mass X + mass Y :=
  sum_union h

theorem massDiff (h : Y ⊆ X) : mass (X \ Y) + mass Y = mass X :=
  sum_sdiff h

theorem codeMass (hp : ∀ n ∈ X, 0 < n) (hd : ∀ n ∈ X, n ∣ D) :
    (D : ℝ) * mass X = code D X := by
  rw [mass, code, mul_sum, Nat.cast_sum]
  apply sum_congr rfl
  intro n hn
  have h : (0 : ℝ) < n := by exact_mod_cast hp n hn
  rw [← mul_div_assoc, mul_one, div_eq_iff h.ne', eq_comm]
  exact_mod_cast Nat.div_mul_cancel (hd n hn)

theorem gridMul (hd : Q ∣ P) (h : grid Q X) : grid P X := by
  obtain ⟨k, rfl⟩ := hd
  obtain ⟨z, hz⟩ := h
  exact ⟨k*z, by push_cast; rw [mul_comm (Q : ℝ), mul_assoc, hz]⟩

theorem gridUnion (hd : Disjoint X Y) (hx : grid P X) (hy : grid P Y) :
    grid P (X ∪ Y) := by
  obtain ⟨x, h⟩ := hx
  obtain ⟨y, g⟩ := hy
  exact ⟨x + y, by rw [massUnion hd, mul_add, h, g, Nat.cast_add]⟩

theorem gridDiff (h : Y ⊆ X) (hx : grid P X) (hy : grid P Y) :
    grid P (X \ Y) := by
  obtain ⟨x, a⟩ := hx
  obtain ⟨y, b⟩ := hy
  have e := congrArg ((P : ℝ) * ·) (massDiff h)
  rw [mul_add, a, b] at e
  have h' : (y : ℝ) ≤ x := by
    rw [← e]
    exact le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (nonnegative _))
  have hyx : y ≤ x := by exact_mod_cast h'
  exact ⟨x-y, by rw [Nat.cast_sub hyx]; exact eq_sub_of_add_eq e⟩

theorem prodAvoids {p : ℕ} (hp : p.Prime) (h : ∀ q ∈ X, ¬p ∣ q) :
    ¬ p ∣ ∏ q ∈ X, q := by
  induction X using Finset.induction_on with
  | empty => simpa using hp.not_dvd_one
  | @insert q X hq ih =>
    rw [prod_insert hq]
    intro bad
    exact (hp.dvd_mul.mp bad).elim (h q (mem_insert_self ..))
      (ih fun i hi => h i (mem_insert_of_mem hi))

theorem primeProdDvd {a : ℕ} (hp : ∀ p ∈ X, Nat.Prime p) (h : ∀ p ∈ X, p ∣ a) :
    (∏ p ∈ X, p) ∣ a := by
  induction X using Finset.induction_on with
  | empty => simp
  | @insert p X hnot ih =>
    rw [prod_insert hnot]
    have pp := hp p (mem_insert_self ..)
    have hc : p.Coprime (∏ q ∈ X, q) := by
      apply pp.coprime_iff_not_dvd.mpr
      apply prodAvoids pp
      intro q hq
      have pq : p ≠ q := fun h' => hnot (h' ▸ hq)
      exact pp.coprime_iff_not_dvd.mp ((Nat.coprime_primes pp
        (hp q (mem_insert_of_mem hq))).mpr pq)
    exact hc.mul_dvd_of_dvd_of_dvd (h p (mem_insert_self ..))
      (ih (fun i hi => hp i (mem_insert_of_mem hi)) (fun i hi => h i (mem_insert_of_mem hi)))

/-- Each omitted ordinary site costs at least one unit after scaling by N. -/
theorem omissionCost (hm : 0 < m) (h : X ⊆ Icc m N) :
    (X.card : ℝ) ≤ (N : ℝ) * mass X := by
  rw [mass, mul_sum]
  calc
    _ = ∑ _ ∈ X, (1 : ℝ) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro n hn
      obtain ⟨lo, hi⟩ := mem_Icc.mp (h hn)
      have pos : (0 : ℝ) < n := by exact_mod_cast hm.trans_le lo
      rw [← mul_div_assoc, mul_one, le_div_iff₀ pos, one_mul]
      exact_mod_cast hi

#print axioms nonnegative
#print axioms massUnion
#print axioms massDiff
#print axioms codeMass
#print axioms gridMul
#print axioms gridUnion
#print axioms gridDiff
#print axioms prodAvoids
#print axioms primeProdDvd
#print axioms omissionCost
end Gap287.G40
