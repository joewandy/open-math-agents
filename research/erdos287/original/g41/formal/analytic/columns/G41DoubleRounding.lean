import G41DoubleKernel

/-! Round the two mixed pairs and the pair of means separately.
The common gcd may be larger than the support of either short column. -/
noncomputable section
namespace Gap287.G41.Double
open Finset MeasureTheory Erdos287 Erdos287.PairPrimeMoment Erdos287.RatioAverage
open scoped Classical SchwartzMap FourierTransform
attribute [local instance] lcmNeZero
set_option maxHeartbeats 1800000

variable (w : Window) (x y : Atom) (m n : ℕ)

theorem mixedCost :
    ‖omitted w x y m n (true,false)‖ ≤
      ((y.q.divisors.card:ℝ)/y.q.totient) * (8*w.C) := by
  have mp := w.mp
  have cp := w.c0
  have q : 0 < (x.q:ℝ) := by exact_mod_cast x.qp
  apply (pairMixedNonzero_bound w.ψ w.Y x.q y.q x.c y.c m n x.unit
    mp cp (mul_nonneg mp.le cp) (div_pos mp q) w.supp w.bounded w.mass w.deriv).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [show (x.q:ℝ) * (w.M/x.q) = w.M by field_simp,
    show 4*w.C*x.q*(w.M/x.q)/w.M = 4*w.C by field_simp]
  have t := (div_le_iff₀ mp).mpr (show (w.Y:ℝ) + w.M*w.C ≤ 2*w.C*w.M by
    linarith only [w.size])
  linarith only [t,w.cp]

theorem mixedReverseCost :
    ‖omitted w x y m n (false,true)‖ ≤
      ((x.q.divisors.card:ℝ)/x.q.totient) * (8*w.C) := by
  unfold omitted
  rw [pairMixedNonzero_swap w.ψ w.Y _ _ _ _ _ _ w.real w.supp,norm_star]
  exact mixedCost w y x n m

theorem averageCost :
    ‖omitted w x y m n (false,false)‖ ≤
      20 * w.C * ((period x y).divisors.card:ℝ)^2 /
        ((x.q.totient:ℝ) * y.q.totient) := by
  apply (norm_tsum_le_tsum_norm
    (summable_nonzero_frequency (pairDispersionFrequency_summable (false,false)
      w.ψ x.q y.q x.c y.c m n)).norm).trans
  exact pairMeanFrequency_nonzero_l1 w.ψ w.mp w.c0 w.mass w.deriv x.q y.q x.c y.c m n

theorem invPhi {q : ℕ} (qp : 0 < q) {U P : ℝ} (up : 0 < U)
    (lo : U ≤ q) (d : (q.divisors.card:ℝ) ≤ P) :
    (q.totient:ℝ)⁻¹ ≤ P/U := by
  rw [← one_div]
  exact (inverse_totient_le_divisor_ratio qp).trans
    (div_le_div₀ (le_trans (Nat.cast_nonneg _) d) d up lo)

theorem roundCost {U P : ℝ} (up : 1 ≤ U) (pp : 1 ≤ P) (cp : w.C ≤ P)
    (l : U ≤ x.q) (r : U ≤ y.q)
    (d : (x.q.divisors.card:ℝ) ≤ P) (e : (y.q.divisors.card:ℝ) ≤ P)
    (f : ((period x y).divisors.card:ℝ) ≤ P) :
    ‖rounding w x y m n‖ ≤ 36 * P^5 / U := by
  have u := zero_lt_one.trans_le up
  have p := zero_lt_one.trans_le pp
  have a (z : Atom) (lz : U ≤ z.q) (dz : (z.q.divisors.card:ℝ) ≤ P) :
      ((z.q.divisors.card:ℝ)/z.q.totient) * (8*w.C) ≤ 8*P^5/U := by
    rw [div_eq_mul_inv]
    calc
      _ ≤ (P * (P/U)) * (8*P) := mul_le_mul (mul_le_mul dz (invPhi z.qp u lz dz)
            (by positivity) p.le) (by linarith only [cp]) (by linarith only [w.c0]) (by positivity)
      _ = 8*P^3/U := by ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ pp (by decide)) (by norm_num)) u.le
  have b : 20 * w.C * ((period x y).divisors.card:ℝ)^2 /
      ((x.q.totient:ℝ) * y.q.totient) ≤ 20 * P^5 / U := by
    rw [div_eq_mul_inv,mul_inv]
    calc
      _ ≤ 20 * P * P^2 * ((P/U)*(P/U)) := by
        have ix := invPhi x.qp u l d
        have iy := invPhi y.qp u r e
        have cz := w.c0
        gcongr
      _ = 20 * P^5 / (U*U) := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) u (le_mul_of_one_le_right u.le up)
  unfold rounding
  apply (norm_add_le ..).trans
  refine (add_le_add (norm_sub_le ..) (averageCost w x y m n)).trans ?_
  rw [norm_neg]
  apply (add_le_add (add_le_add ((mixedCost w x y m n).trans (a _ r e))
    ((mixedReverseCost w x y m n).trans (a _ l d))) b).trans_eq
  ring

#print axioms mixedCost
#print axioms averageCost
#print axioms roundCost
end Gap287.G41.Double
