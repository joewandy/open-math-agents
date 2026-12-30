import WordBound
import LocalBound

/-!
# A finite bound from local estimates and word counting

The local estimates, the upper bound on each price and the arithmetic
height bounds are explicit inputs. Empty sets of surviving words need
no analytic input. Each test may use different constants.
-/

namespace Gap287.G26

open Finset

/-- The same H, C and c have to work for all positive local parameters
within one test, while the witness U may depend on the parameter. -/
def BlockBound (r n k : ℕ) (w δ : ℝ) : Prop :=
  k = 0 ∨ ∃ H C c : ℝ, 0 ≤ C ∧ 0 < c ∧ LocalBound.Estimates k C c H w ∧
    H ≤ (n : ℝ) * (w * Real.log (r : ℝ) - δ)

variable {I : Type*} [Fintype I] [Nonempty I] {w δ : ℝ} {n : ℕ}

/-- This form allows any nonnegative weights. No sign assumption is
needed on δ until dividing by the loss factor. -/
theorem joined_bound {P : Type*} (s : Finset P)
    (v : P → I → ℕ) (b : P → ℕ) (weight : P → ℝ)
    (weights : ∀ p ∈ s, 0 ≤ weight p) (hw : 0 < w)
    (blocks : ∀ p ∈ s, BlockBound (Fintype.card I) n #(below n (v p) (b p)) w δ) :
    (1 - Real.exp (-(n : ℝ) * δ / w)) * (∑ p ∈ s, b p * weight p) ≤
      (n : ℝ) / Fintype.card I * ∑ i, ∑ p ∈ s, v p i * weight p := by
  apply weighted_bound s n _ v b weight weights
  intro p hp
  rcases blocks p hp with hz | ⟨H, C, c, hC, hc, est, cheap⟩
  · rw [hz, Nat.cast_zero]
    positivity
  · rw [mul_comm (Real.exp _)]
    exact LocalBound.power_bound Fintype.card_pos hw hC hc est cheap

/-- For positive n and δ, bound the logarithmic depth per copy by the
mean upper bound on the logarithms of the label weights. -/
theorem height_per_copy (s : Finset ℕ) (v : ℕ → I → ℕ) (b : ℕ → ℕ)
    (a : I → ℕ) (A : ℝ) (primes : ∀ p ∈ s, p.Prime)
    (hn : 0 < n) (hδ : 0 < δ) (hw : 0 < w)
    (blocks : ∀ p ∈ s, BlockBound (Fintype.card I) n #(below n (v p) (b p)) w δ)
    (valuation : ∀ i, (∑ p ∈ s, v p i * Real.log (p : ℝ)) ≤ Real.log (a i : ℝ))
    (mean : (∑ i, Real.log (a i : ℝ)) / Fintype.card I ≤
      A - Real.log (Fintype.card I : ℝ) / 2) :
    (∑ p ∈ s, b p * Real.log (p : ℝ)) / (n : ℝ) ≤
      (A - Real.log (Fintype.card I : ℝ) / 2) / (1 - Real.exp (-(n : ℝ) * δ / w)) := by
  have weights : ∀ p ∈ s, 0 ≤ Real.log (p : ℝ) := by
    intro p hp
    exact Real.log_nonneg (by exact_mod_cast (primes p hp).one_le)
  have h := joined_bound s v b (fun p => Real.log (p : ℝ)) weights hw blocks
  have pn : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have pos : 0 < 1 - Real.exp (-(n : ℝ) * δ / w) := by
    rw [sub_pos, Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos pn) hδ) hw
  rw [le_div_iff₀ pos, div_mul_eq_mul_div, div_le_iff₀ pn, mul_comm _ (1 - _)]
  apply h.trans
  calc
    _ ≤ (n : ℝ) / Fintype.card I * ∑ i, Real.log (a i : ℝ) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => valuation i) (by positivity)
    _ = n * ((∑ i, Real.log (a i : ℝ)) / Fintype.card I) := by ring
    _ ≤ _ := by rw [mul_comm _ (n : ℝ)]; exact mul_le_mul_of_nonneg_left mean pn.le

#print axioms joined_bound
#print axioms height_per_copy

end Gap287.G26
