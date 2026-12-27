import OddExistence

/-!
The three prime bands have small reciprocal mass. These are exactly the
possible varying prime factors of a support element. The odd multiplier
is fixed and smaller than every prime in the bands.
-/

noncomputable section
namespace Gap287.G23.OddSupport

open Finset Real Rect
open scoped Classical

def harmonic (C : Finset ℕ) := ∑ q ∈ C, 1/(q:ℝ)

theorem harmonic_union (C D : Finset ℕ) :
    harmonic (C ∪ D) ≤ harmonic C + harmonic D := by
  have nn : 0 ≤ harmonic (C ∩ D) := sum_nonneg fun _ _ => by positivity
  have eq : harmonic (C ∪ D) + harmonic (C ∩ D) = harmonic C + harmonic D :=
    by unfold harmonic; rw [sum_union_inter]
  linarith

theorem harmonic_band {l u c : ℝ} (lp : 0 < l) (ord : l ≤ u) (cp : 0 < c) (cl : c ≤ log l) :
    harmonic (band l u) ≤ 1.4*u/(l*c) := by
  have up := lp.trans_le ord
  have low (j) (hj : j ∈ band l u) := ((mem_band lp.le up.le).mp hj).2.1
  have cap : (#(band l u):ℝ)*c ≤ 1.4*u := by
    calc
      _ = ∑ _j ∈ band l u, c := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ j ∈ band l u, log (j:ℝ) :=
        sum_le_sum fun j hj => cl.trans (log_le_log lp (low j hj).le)
      _ ≤ _ := by
        rw [band_weight ord]
        exact (sub_le_self _ (Chebyshev.theta_nonneg l)).trans (theta_elementary_upper up.le)
  calc
    _ ≤ ∑ _j ∈ band l u, 1/l :=
      sum_le_sum fun j hj => one_div_le_one_div_of_le lp (low j hj).le
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_div_iff₀ lp (mul_pos lp cp)]
      linarith only [mul_le_mul_of_nonneg_left cap lp.le]

variable {n x j t : ℕ} {a b Z : ℝ} (g : Layout n x a b Z)

theorem Layout.harmonic_bound : harmonic g.markers < 0.15 := by
  have := g.up
  have := g.vp
  have xp : 0 < (x:ℝ) := by exact_mod_cast g.s.xp
  have mass (l : ℝ) (hl : a ≤ l) : 300 ≤ log l := by
    have le := log_le_log g.s.ap hl
    linarith only [le,g.s.large,g.s.log_a]
  have h1 : harmonic (upper x) ≤ 0.011 := by
    refine le_trans (harmonic_band (by positivity) (by linarith) (by norm_num)
      (mass (0.45*x) (by linarith only [g.s.xlarge,g.s.ap]))) ?_
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h2 : harmonic (part g.u) ≤ 0.007 := by
    refine le_trans (harmonic_band (by positivity) (by linarith) (by norm_num)
      (mass (0.75*g.u) (by linarith only [g.rows.low,g.s.ap]))) ?_
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h3 : harmonic (part g.v) ≤ 0.125 := by
    have big : 15 ≤ log (0.75*g.v) := by
      have cmp := log_le_log (show 0 < (2:ℝ)^22 by positivity)
        (show (2:ℝ)^22 ≤ 0.75*g.v by linarith only [g.cols.low,g.s.large])
      rw [log_pow] at cmp
      norm_num at cmp
      linarith only [cmp,log_two_gt_d9]
    refine le_trans (harmonic_band (by positivity) (by linarith) (by norm_num) big) ?_
    rw [div_le_iff₀ (by positivity)]
    linarith
  unfold Layout.markers
  linarith only [h1,h2,h3,harmonic_union (upper x) (part g.u),
    harmonic_union (upper x ∪ part g.u) (part g.v)]

#print axioms harmonic_union
#print axioms harmonic_band
#print axioms Layout.harmonic_bound
end Gap287.G23.OddSupport
end
