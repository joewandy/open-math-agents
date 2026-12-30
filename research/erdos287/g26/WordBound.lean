import Mathlib

/-!
# Counting words below additive thresholds

For any finite alphabet, count the fraction of words whose total cost is
smaller than a threshold. The weighted result assumes a common bound on
that fraction for each of a finite set of tests. The costs, thresholds and
weights are inputs. No tensor-functional estimate is assumed or proved here.
-/

namespace Gap287.G26

open Finset

variable {I : Type*} [Fintype I] {n : ℕ}

/-- Exchange an extra letter with one letter inside the word. -/
private def exchange (j : Fin n) : I × (Fin n → I) ≃ I × (Fin n → I) :=
  let swap := fun z : I × (Fin n → I) => (z.2 j, Function.update z.2 j z.1)
  have inv : Function.Involutive swap := by
    rintro ⟨i, x⟩
    simp [swap]
  ⟨swap, swap, inv, inv⟩

/-- Total weight at one position, clearing the alphabet size. -/
private theorem atPosition (v : I → ℕ) (j : Fin n) :
    Fintype.card I * (∑ x : Fin n → I, v (x j)) =
    Fintype.card I ^ n * ∑ i, v i := by
  have h := (exchange (I := I) j).sum_comp (fun z => v z.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  change (∑ _i : I, ∑ x : Fin n → I, v (x j)) =
    (∑ i : I, ∑ _x : Fin n → I, v i) at h
  simpa only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
    smul_eq_mul, ← mul_sum] using h

/-- The set of words that pass the strict threshold test. -/
def below (n : ℕ) (v : I → ℕ) (b : ℕ) : Finset (Fin n → I) :=
  univ.filter fun x => ∑ j, v (x j) < b

/-- A word outside the filter costs at least b. The inequality has no
division, so it also holds at n = 0 and on an empty alphabet. -/
theorem word_bound (n : ℕ) (v : I → ℕ) (b : ℕ) :
    Fintype.card I * (b * (Fintype.card I ^ n - #(below n v b))) ≤
      n * (Fintype.card I ^ n * ∑ i, v i) := by
  let cost := fun x : Fin n → I => ∑ j, v (x j)
  have split : Fintype.card I ^ n - #(below n v b) =
      #(univ.filter fun x => ¬cost x < b) := by
    have h := card_filter_add_card_filter_not (s := univ) (fun x => cost x < b)
    rw [card_univ, Fintype.card_fun, Fintype.card_fin] at h
    rw [← h]
    exact Nat.add_sub_cancel_left _ _
  have mark : b * (Fintype.card I ^ n - #(below n v b)) ≤ ∑ x, cost x := by
    rw [split, card_filter, mul_sum]
    refine sum_le_sum fun x _ => ?_
    by_cases h : cost x < b
    · simp [h]
    · simpa [h] using le_of_not_gt h
  apply (Nat.mul_le_mul_left (Fintype.card I) mark).trans
  unfold cost
  rw [sum_comm, mul_sum]
  simp only [atPosition, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, le_refl]

variable [Nonempty I]

private theorem mean_bound (n : ℕ) (v : I → ℕ) (b : ℕ) (ρ : ℝ)
    (h : (#(below n v b) : ℝ) ≤ ρ * (Fintype.card I : ℝ) ^ n) :
    (1 - ρ) * (b : ℝ) ≤ (n : ℝ) / Fintype.card I * ∑ i, (v i : ℝ) := by
  have sub : #(below n v b) ≤ Fintype.card I ^ n := by
    simpa only [card_univ, Fintype.card_fun, Fintype.card_fin] using
      (card_le_univ (below n v b))
  have raw := Nat.cast_le (α := ℝ) |>.mpr (word_bound n v b)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub sub] at raw
  push_cast at raw
  have pos : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hp := pow_pos pos n
  have bound : (1 - ρ) * (Fintype.card I : ℝ)^n ≤
      (Fintype.card I : ℝ)^n - #(below n v b) := by
    rw [sub_mul, one_mul]
    exact sub_le_sub_left h _
  rw [div_mul_eq_mul_div, le_div_iff₀ pos]
  apply le_of_mul_le_mul_left _ hp
  calc
    _ = (Fintype.card I : ℝ) * (b * ((1 - ρ) * (Fintype.card I : ℝ)^n)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg b)) pos.le
    _ ≤ _ := raw
    _ = _ := by ring

/-- Apply the same fraction bound to each test with an arbitrary nonnegative
weight. In the prime application take w p = log p and v p i equal to the
valuation of the coefficient of letter i at p. -/
theorem weighted_bound {P : Type*} (s : Finset P) (n : ℕ) (ρ : ℝ)
    (v : P → I → ℕ) (b : P → ℕ) (w : P → ℝ) (hw : ∀ p ∈ s, 0 ≤ w p)
    (h : ∀ p ∈ s, (#(below n (v p) (b p)) : ℝ) ≤ ρ * (Fintype.card I : ℝ) ^ n) :
    (1 - ρ) * (∑ p ∈ s, b p * w p) ≤
      (n : ℝ) / Fintype.card I * ∑ i, ∑ p ∈ s, v p i * w p := by
  rw [sum_comm (s := univ) (t := s), mul_sum, mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [← sum_mul, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mean_bound n _ _ ρ (h p hp)) (hw p hp)

#print axioms word_bound
#print axioms weighted_bound

end Gap287.G26
