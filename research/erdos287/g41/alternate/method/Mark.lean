import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Each factor is tagged with the label on which it occurs.
The weights are logarithms to base X. -/
noncomputable section
namespace Gap287.G41.MarkedPairs
open Finset
open scoped Classical
set_option maxHeartbeats 1800000

variable {α : Type*} [DecidableEq α]

theorem incidences (s : Finset α) (x : α → ℝ) (l : ℕ) :
    (s.card : ℝ) * (∑ a ∈ s.powersetCard l, ∑ p ∈ a, x p) =
    (l : ℝ) * (s.card.choose l : ℝ) * ∑ p ∈ s, x p := by
  cases l with
  | zero => simp
  | succ l =>
    have mem (a : Finset α) (ha : a ∈ s.powersetCard (l+1)) :
        (∑ p ∈ a, x p) = ∑ p ∈ s, if p ∈ a then x p else 0 := by
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (mem_powersetCard.mp ha).1]
    rw [sum_congr rfl mem, sum_comm, mul_sum, mul_sum]
    refine sum_congr rfl fun p hp => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have one : ({p} : Finset α) ⊆ s := singleton_subset_iff.mpr hp
    have e := card_filter_powersetCard_subset {p} s (l+1) one (by simp)
    simp only [singleton_subset_iff, card_singleton, Nat.add_sub_cancel] at e
    rw [e, ← mul_assoc]
    have pos : 0 < s.card := card_pos.mpr ⟨p,hp⟩
    have id : s.card * (s.card - 1).choose l = (l+1)*s.card.choose (l+1) := by
      have u := Nat.add_one_mul_choose_eq (s.card-1) l
      rw [Nat.sub_add_cancel pos, Nat.mul_comm _ (l+1)] at u
      exact u
    rw [show (s.card : ℝ) * ((s.card-1).choose l : ℝ) =
         (↑(l+1 : ℕ) : ℝ) * ↑(s.card.choose (l+1)) by exact_mod_cast id]

def cheap (s : Finset α) (x : α → ℝ) (l : ℕ) :=
  (s.powersetCard l).filter (fun a => (∑ p ∈ a, x p) ≤ (0.970 : ℝ))

/-- At least a hundredth of the products fit inside the unused support. -/
theorem affordable (s : Finset α) (x : α → ℝ) (l : ℕ)
    (hne : 0 < s.card) (hl : 25*l ≤ 12*s.card)
    (pos : ∀ p ∈ s, 0 ≤ x p) (size : (∑ p ∈ s, x p) ≤ 2.000002) :
    s.card.choose l ≤ 100 * (cheap s x l).card := by
  let C := s.powersetCard l
  let f := fun a : Finset α => ∑ p ∈ a, x p
  have a : 0.970 * ((C.card : ℝ) - ((cheap s x l).card : ℝ)) ≤ ∑ u ∈ C, f u := by
    have b : 0.970 * (C.card : ℝ) ≤ ∑ u ∈ C, (f u + if f u ≤ 0.970 then 0.970 else 0) := by
      rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun u hu => ?_
      have nn : 0 ≤ f u := sum_nonneg fun p hp => pos p ((mem_powersetCard.mp hu).1 hp)
      split <;> linarith
    rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul] at b
    change 0.970 * (C.card : ℝ) ≤ (∑ u ∈ C, f u) + ((cheap s x l).card : ℝ) * 0.970 at b
    linarith
  have cs : C.card = s.card.choose l := card_powersetCard l s
  have i := incidences s x l
  change (s.card : ℝ) * (∑ u ∈ C, f u) = _ at i
  have hh := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℝ) s.card)
  rw [i,cs] at hh
  have hl' : 25*(l:ℝ) ≤ 12*(s.card : ℝ) := by exact_mod_cast hl
  have hi := mul_le_mul_of_nonneg_left size (show 0 ≤ (l:ℝ)*(s.card.choose l : ℝ) by positivity)
  have hlo := mul_le_mul_of_nonneg_right hl' (Nat.cast_nonneg (α := ℝ) (s.card.choose l))
  have z : 0 < (s.card : ℝ) := by exact_mod_cast hne
  have claim : (s.card.choose l : ℝ) ≤ 100 * ((cheap s x l).card : ℝ) := by
    apply le_of_mul_le_mul_left _ z
    linarith [show 0 ≤ (s.card:ℝ)*(s.card.choose l : ℝ) by positivity]
  exact_mod_cast claim

/-- Group all possible factor counts into triples. The marked size grows
by one in each block. This avoids a numerical check out to 200 million. -/
theorem growth (n l : ℕ) (h : n + 1 ≤ 3*l) :
    3 * n.descFactorial l ≤ 2 * (n+1).descFactorial l := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n+1 by omega)
  have u := Nat.succ_descFactorial n l
  calc
    _ = 3 * ((n+1) * n.descFactorial l) := by ring
    _ = (3 * (n+1-l)) * (n+1).descFactorial l := by rw [← u, mul_assoc]
    _ ≤ (2 * (n+1)) * (n+1).descFactorial l :=
      Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

theorem growth3 (n l : ℕ) (hn : 300 ≤ n) (h : n + 2 ≤ 3*l) :
    576 * n.descFactorial l ≤ (n+3).descFactorial (l+1) := by
  rw [Nat.succ_descFactorial_succ]
  have u := growth n l (by omega)
  have v := growth (n+1) l h
  change 3 * (n+1).descFactorial l ≤ 2 * (n+2).descFactorial l at v
  calc
    _ ≤ 300 * (n+2).descFactorial l := by omega
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

set_option maxRecDepth 4096 in
set_option exponentiation.threshold 500 in
theorem decay (j : ℕ) :
    (15*10^23) * 2^j * 2^(300+3*j) * 36^(144+j) ≤
    (300+3*j).descFactorial (144+j) := by
  induction j with
  | zero => decide +kernel
  | succ j ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, show 144 + (j+1) = 144+j+1 by omega, pow_succ 36, pow_add _ _ 3, pow_succ 2 j]
    apply le_trans _ (growth3 (300+3*j) (144+j) (by omega) (by omega))
    apply le_trans _ (Nat.mul_le_mul_left 576 ih)
    exact le_of_eq (by ring)

#print axioms growth3
#print axioms decay

/-- A pointwise comparison. Each product of the two truncated sums is
bounded in norm by 2 to the power of the total number of factors. -/
theorem point (s : Finset α) (x : α → ℝ) (j : ℕ)
    (lo : 300 + 3*j ≤ s.card) (hi : s.card ≤ 302 + 3*j)
    (pos : ∀ p ∈ s, 0 ≤ x p) (size : (∑ p ∈ s, x p) ≤ 2.000002) :
    ((15*10^23) * 2^j * 36^(144+j)) * 2^s.card ≤
       400 * ((144+j).factorial * (cheap s x (144+j)).card) := by
  have hs := affordable s x (144+j) (by omega) (by omega) pos size
  have hu := le_trans (Nat.choose_le_choose _ lo) hs
  have hd := decay j
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hd
  have h2 : 2^s.card ≤ 2^(300+3*j) * 2^2 := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ ((15*10^23) * 2^j * 36^(144+j)) * (2^(300+3*j) * 2^2) :=
      Nat.mul_le_mul_left _ h2
    _ = 4 * ((15*10^23) * 2^j * 2^(300+3*j) * 36^(144+j)) := by
      generalize 2^(300+3*j) = y
      ring
    _ ≤ 4 * ((144+j).factorial * (100 * (cheap s x (144+j)).card)) :=
      Nat.mul_le_mul_left _ (hd.trans (Nat.mul_le_mul_left _ hu))
    _ = _ := by ring

variable {ι : Type*}

def marks (A : Finset ι) (w : ι → ℝ) (s : ι → Finset α) (x : α → ℝ) (j : ℕ) :=
  ∑ u ∈ A, w u * ↑((144+j).factorial * (cheap (s u) x (144+j)).card)

def contribution (A : Finset ι) (w R : ι → ℝ) := ∑ u ∈ A, w u * |R u|

/-- The marked-divisor bound is an analytic premise on the actual weighted sample.
The factor d is the label's predicted prime mass. -/
theorem block (A : Finset ι) (w R : ι → ℝ) (s : ι → Finset α) (x : α → ℝ) (j : ℕ) (d : ℝ)
    (wn : ∀ u ∈ A, 0 ≤ w u)
    (lo : ∀ u ∈ A, 300 + 3*j ≤ (s u).card)
    (hi : ∀ u ∈ A, (s u).card ≤ 302 + 3*j)
    (pos : ∀ u ∈ A, ∀ p ∈ s u, 0 ≤ x p)
    (size : ∀ u ∈ A, (∑ p ∈ s u, x p) ≤ 2.000002)
    (weight : ∀ u ∈ A, |R u| ≤ 2^(s u).card)
    (crt : marks A w s x j ≤ 5*10^16 * d^2 * 36^(144+j)) :
    2^j * contribution A w R ≤ 0.0000135 * d^2 := by
  have e : ((15*10^23) * (2:ℝ)^j * 36^(144+j)) * contribution A w R ≤
        400 * marks A w s x j := by
    rw [contribution, marks, mul_sum, mul_sum]
    refine sum_le_sum fun u hu => ?_
    rw [mul_left_comm, mul_left_comm (400:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (wn u hu)
    refine le_trans (mul_le_mul_of_nonneg_left (weight u hu) (by positivity)) ?_
    exact_mod_cast point (s u) x j (lo u hu) (hi u hu) (pos u hu) (size u hu)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (15*10^23) * 36^(144+j) by positivity)
  have tpos : 0 ≤ (36:ℝ)^(144+j) := by positivity
  generalize (36:ℝ)^(144+j) = t at *
  linarith only [e,crt,mul_nonneg (sq_nonneg d) tpos]
#print axioms point
#print axioms block

theorem series (b : ℕ → ℝ) (d : ℝ)
    (hb : ∀ j : ℕ, 2^j * b j ≤ 0.0000135 * d^2) (m : ℕ) :
    (∑ j ∈ range m, b j) ≤ 0.000027 * d^2 := by
  have a (n : ℕ) :
      2^n * (∑ j ∈ range n, b j) ≤ (2^n - 1) * (0.000027 * d^2) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, pow_succ]
      linarith only [ih,hb n]
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^m by positivity)
  linarith only [a m,sq_nonneg d]

/-- The coefficient was bounded in absolute value by 1 for every ordered pair. -/
theorem ordered (k d B : ℝ) (hk : 0 ≤ k) (hd : 0 ≤ d) (top : k*d ≤ 36)
    (cost : B ≤ k^2 * (0.000027 * d^2)) : B ≤ 0.001 * (k*d) := by
  linarith only [cost, mul_le_mul_of_nonneg_right top (mul_nonneg hk hd),mul_nonneg hk hd]

theorem remaining (wide tail core T : ℝ) (hw : wide ≤ 0.354 * T)
    (ht : tail ≤ 0.001 * T) (hc : core ≤ 0.325 * T) :
    wide + tail + core ≤ 0.680 * T := by linarith

#print axioms series
#print axioms ordered
#print axioms remaining

#print axioms incidences
#print axioms affordable
end Gap287.G41.MarkedPairs
