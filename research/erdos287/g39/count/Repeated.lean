import Surplus

namespace Gap287.Count
open Finset
set_option maxHeartbeats 1400000

/-- Uniform concentration for the short polynomial. -/
theorem chord {y : ℝ} (lo : 0 ≤ y) (hi : y ≤ 2) :
    (1+y)^4 ≤ 1+40*y := by
  have a : 0 ≤ y^2 + 6*y + 18 := by linarith [sq_nonneg y]
  linarith only [mul_nonneg (mul_nonneg lo (sub_nonneg.mpr hi)) a]

/-- Count positive arguments first. F is the signed score, w the normalized short square. -/
theorem many {s : Finset ℕ} {w F : ℕ → ℝ} (k : ℝ)
    (hn : ∀ n ∈ s, 0 ≤ w n)
    (hb : ∀ n ∈ s, F n ≤ k^2)
    (hs : 1/20 ≤ ∑ n ∈ s, w n * F n) :
    1/400 ≤ k^4 * ((s.filter (fun n => 0 < F n)).card : ℝ) * ∑ n ∈ s, w n^2 := by
  let z := s.filter (fun n => 0 < F n)
  have hx : 1/20 ≤ k^2 * ∑ n ∈ z, w n := by
    apply hs.trans
    unfold z
    rw [sum_filter, mul_sum]
    apply sum_le_sum
    intro n h
    split
    · rw [mul_comm (w n)]
      exact mul_le_mul_of_nonneg_right (hb n h) (hn n h)
    · next nh =>
      simp only [mul_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (hn n h) (le_of_not_gt nh)
  have a := sum_mul_sq_le_sq_mul_sq z (fun _ => (1:ℝ)) w
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at a
  have b : (∑ n ∈ z, w n ^ 2) ≤ ∑ n ∈ s, w n ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => sq_nonneg _)
  have d := a.trans (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _))
  have e := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/20) hx 2
  rw [mul_pow, ← pow_mul] at e
  rw [mul_assoc]
  exact le_trans (by norm_num : (1:ℝ)/400 ≤ (1/20)^2)
    (e.trans (mul_le_mul_of_nonneg_left d (by rw [pow_mul]; exact sq_nonneg (k^2))))

/-- Fix the same two labels on all the arguments retained here. -/
theorem fixedLabels {X : Finset ℕ} {E : Finset (ℕ × ℕ)} {B : ℕ}
    (f : ℕ → ℕ × ℕ) (hf : ∀ n ∈ X, f n ∈ E)
    (hs : E.card * B < X.card) :
    ∃ e ∈ E, B < (X.filter (fun n => f n = e)).card := by
  by_contra! small
  let t := fun e => X.filter (fun n => f n = e)
  have h : X ⊆ E.biUnion t := fun n hn =>
    mem_biUnion.mpr ⟨f n,hf n hn,mem_filter.mpr ⟨hn,rfl⟩⟩
  have hp := (card_le_card h).trans card_biUnion_le
  have b : (∑ e ∈ E, (t e).card) ≤ ∑ _ ∈ E, B := sum_le_sum small
  rw [sum_const, smul_eq_mul] at b
  exact not_le.mpr hs (hp.trans b)

#print axioms chord
#print axioms many
#print axioms fixedLabels
end Gap287.Count
