import FiveTolerance
import FiveSupport

/-! Chebyshev's bound supplies the reciprocal mass cutoff.
The calculation adapts the harmonic estimate in OddMarkers. -/

noncomputable section
namespace Gap287.G23.Five
open Finset FiveCenters
open scoped Classical
open Real

def markers (y v : ℝ) : Finset ℕ := ⌊v⌋₊.primesLE.filter (fun q : ℕ => y < q)
def mass (P : Finset ℕ) := ∑ q ∈ P, 1/(q:ℝ)

variable {y v c : ℝ} {q : ℕ}

theorem mark (h : q ∈ markers y v) : q.Prime ∧ y < q :=
  ⟨(Nat.mem_primesLE.mp (mem_filter.mp h).1).2,(mem_filter.mp h).2⟩

theorem in_markers (p : q.Prime) (lo : y < q) (hi : (q:ℝ) ≤ v) :
    q ∈ markers y v := mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hi,p⟩,lo⟩

theorem mass_subadd (A B : Finset ℕ) : mass (A ∪ B) ≤ mass A + mass B := by
  have nonneg : 0 ≤ mass (A ∩ B) := sum_nonneg fun _ _ => by positivity
  unfold mass at *
  exact (le_add_of_nonneg_right nonneg).trans_eq (sum_union_inter ..)

theorem marker_cost (pos : 0 < y) (vp : 0 ≤ v) (cp : 0 < c) (loglo : c ≤ log y) :
    mass (markers y v) ≤ 1.4*v/(y*c) := by
  have l4 : log 4 ≤ 1.4 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
    norm_num
    linarith [log_two_lt_d9]
  have bound : (#(markers y v):ℝ)*c ≤ 1.4*v := by
    calc
      _ = ∑ _q ∈ markers y v, c := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ q ∈ markers y v, log (q:ℝ) :=
        sum_le_sum fun _ h => loglo.trans (log_le_log pos (mark h).2.le)
      _ ≤ Chebyshev.theta v := by
        rw [Chebyshev.theta_eq_theta_coe_floor v,Chebyshev.theta_eq_sum_primesLE_log]
        refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_
        exact fun _ h _ =>
          log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp h).2.one_lt.le)
      _ ≤ log 4*v := Chebyshev.theta_le_log4_mul_x vp
      _ ≤ _ := mul_le_mul_of_nonneg_right l4 vp
  calc
    _ ≤ ∑ _q ∈ markers y v, 1/y :=
      sum_le_sum fun _ h => one_div_le_one_div_of_le pos (mark h).2.le
    _ = (#(markers y v):ℝ)/y := by rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
    _ ≤ _ := by
      rw [div_le_div_iff₀ pos (mul_pos pos cp)]
      linarith only [mul_le_mul_of_nonneg_left bound pos.le]

theorem high_cost (ly : 0 < y) (high : 300 ≤ log y) :
    mass (markers y (4*y)) ≤ 0.02 := by
  refine (marker_cost ly (by positivity) (by norm_num) high).trans ?_
  rw [div_le_iff₀ (by positivity)]
  linarith only [ly]

theorem low_cost (ly : 0 < y) (low : 32 ≤ log y) :
    mass (markers y (3*y)) ≤ 0.14 := by
  refine (marker_cost ly (by positivity) (by norm_num) low).trans ?_
  rw [div_le_iff₀ (by positivity)]
  linarith only [ly]

namespace Scale

variable {L u : ℝ} (s : Scale L u)
include s

theorem large_a : 12000000*u < a L := by
  have big := pow_div_factorial_le_exp _ s.bp.le 6
  rw [show exp (b L) = a L from exp_log s.ap] at big
  norm_num [Nat.factorial] at big
  have le := pow_le_pow_left₀ (by norm_num) s.b_low 5
  have h := mul_le_mul_of_nonneg_right le s.bp.le
  linarith only [big,h,s.bp,s.max]

theorem top_low : a L ≤ 0.45*width L u := by
  have lo := Nat.le_ceil (10^23*u^2*a L*b L)
  have le := mul_le_mul (one_le_pow₀ s.min (n := 2)) s.b_low (by norm_num) (sq_nonneg u)
  have h := mul_le_mul_of_nonneg_right le s.ap.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left lo (by norm_num : (0:ℝ) ≤ 0.45))
  linarith only [h,s.ap]

theorem row_low : a L ≤ 200*L := by
  have h : ell L ≤ L := log_le_self s.lp.le
  linarith only [s.a_high,h,s.one]

theorem bottom {z : ℝ} (lo : 10^18*u^2*b L ≤ z) :
    12000000*u < z ∧ 0 < z ∧ 32 ≤ log z := by
  have us : u ≤ u^2 := le_self_pow₀ s.min (by decide)
  have large := mul_le_mul us s.b_low (by norm_num) (sq_nonneg u)
  have big : 10^18*u ≤ z := by linarith only [lo,large,s.up]
  have below : (10:ℝ)^18 ≤ z := by linarith only [big,s.min]
  have pos : 0 < z := by linarith only [below]
  refine ⟨by linarith only [big,s.up],pos,?_⟩
  apply (le_log_iff_exp_le pos).mpr
  rw [show (32:ℝ) = (↑(32:ℕ):ℝ)*1 by norm_num,exp_nat_mul]
  exact (pow_le_pow_left₀ (exp_pos 1).le
    (by linarith [exp_one_lt_d9] : exp 1 ≤ (3:ℝ)) 32).trans
      ((by norm_num : (3:ℝ)^32 ≤ 10^18).trans below)

end Scale

end Gap287.G23.Five
end
