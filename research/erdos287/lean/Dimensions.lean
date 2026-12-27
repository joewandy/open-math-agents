import Rectangle

/-!
A sufficient pair of logarithmic inequalities for the product hypotheses,
and the final numerical margin at T = 160 ℓ.
-/

open Finset Real
namespace Gap287.G23.Rect

variable {p a : ℕ} {R T U V L ℓ : ℝ} {A B : Finset ℕ}

/-- Turn a lower bound on the logarithm of each factor into a strict
lower bound on the product itself. -/
theorem large_product {G : Finset ℕ} {u x : ℝ} (pos : 0 < x) (up : 0 < u)
    (factors : ∀ i ∈ G, u ≤ (i:ℝ)) (low : log x < #G * log u) :
    x < ((∏ i ∈ G, i : ℕ) : ℝ) := by
  have pp (i) (hi : i ∈ G) := up.trans_le (factors i hi)
  rw [Nat.cast_prod]
  apply (Real.log_lt_log_iff pos (prod_pos pp)).mp
  rw [log_prod (fun i hi => (pp i hi).ne')]
  refine low.trans_le ?_
  simpa using sum_le_sum (s := G) fun i hi => Real.log_le_log up (factors i hi)

/-- It suffices to check the two displayed logarithmic inequalities
in the paper and the range of the products. -/
theorem rectangle_of_logs (pp : 0 < p) (rp : 0 < R) (up : 1 ≤ U) (vp : 1 ≤ V)
    (rows : ∀ r ∈ A, r.Prime ∧ U < (r:ℝ) ∧ (r:ℝ) ≤ R)
    (cols : ∀ s ∈ B, s.Prime ∧ V < (s:ℝ) ∧ (s:ℝ) ≤ T)
    (small : ∀ r ∈ A, ∀ s ∈ B, 0 < a*r*s ∧ a*r*s < p)
    (supply : log (p*R) < 3*(#A:ℝ)/4 * log U)
    (overlap : log R < (#B:ℝ)/2 * log V) :
    Rectangle p a R T A B := by
  refine ⟨fun i hi => ⟨(rows i hi).1, (rows i hi).2.2⟩,
    fun i hi => ⟨(cols i hi).1, (cols i hi).2.2⟩, small, ?_, ?_⟩
  · intro G sub many
    have e : 3*(#A:ℝ) < 4*(#G:ℝ) := by exact_mod_cast many
    apply large_product (by positivity) (zero_lt_one.trans_le up)
      (fun i hi => (rows i (sub hi)).2.1.le)
    exact supply.trans_le (mul_le_mul_of_nonneg_right (by linarith only [e]) (log_nonneg up))
  · intro J sub many
    have e : (#B:ℝ) < 2*(#J:ℝ) := by exact_mod_cast many
    apply le_of_lt
    apply large_product rp (zero_lt_one.trans_le vp) (fun i hi => (cols i (sub hi)).2.1.le)
    exact overlap.trans_le (mul_le_mul_of_nonneg_right (by linarith only [e]) (log_nonneg vp))

/-- In the dimensions of the application the energy is strictly above L. -/
theorem margin (pos : 0 < L) (ell : 0 < ℓ)
    (many : 375000 * L * ℓ^2 < #A) (cols : 10 < #B) :
    L < (#A:ℝ) * #B / (128*(160*ℓ)^2) := by
  have c : (10:ℝ) < #B := by exact_mod_cast cols
  have e := mul_lt_mul_of_pos_left c (show 0 < 375000 * L * ℓ^2 by positivity)
  have f := mul_le_mul_of_nonneg_right many.le (Nat.cast_nonneg (α := ℝ) #B)
  apply (lt_div_iff₀ (by positivity)).mpr
  linarith only [e, f, show 0 < L*ℓ^2 by positivity]

#print axioms large_product
#print axioms rectangle_of_logs
#print axioms margin
end Gap287.G23.Rect
