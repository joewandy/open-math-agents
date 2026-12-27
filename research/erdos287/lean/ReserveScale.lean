import ReserveGoal
import ReserveNumbers
import FiveTolerance

/-! The actual parameters imply all the numerical room used below. -/

noncomputable section
namespace Gap287.G23.Reserve
open Finset Real Five

variable {L u : ℝ} {N : ℕ}

theorem log_room (s : Scale L u) :
    10^6 * (2 * cutoff L u)^16 ≤ exp (L*0.001) := by
  have lp := s.lp
  have ep := s.ep
  have cap : 2*cutoff L u ≤ 10^9 * L^2 := by
    have h := mul_le_mul_of_nonneg_right s.row_room lp.le
    unfold cutoff
    linarith only [h,sq_nonneg L]
  have price : (0:ℝ) < 2*cutoff L u := by linarith only [s.threshold]
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ price.le cap 16)
    (by norm_num : (0:ℝ) ≤ 10^6)) ?_
  rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_mul (by positivity) (by positivity),log_pow,log_pow]
  norm_num only [Nat.cast_ofNat]
  have big := mul_le_mul_of_nonneg_right s.large ep.le
  rw [show log L=ell L by rfl]
  linarith only [big,s.leads,s.large,log_ten]

theorem log_numbers (s : Scale (log N) u) :
    Numbers N (limit N) (scale N) (cutoff (log N) u) := by
  have pos : (0:ℝ) < N := by
    by_contra! bad
    have h := s.one
    rw [le_antisymm bad (Nat.cast_nonneg _),log_zero] at h
    norm_num at h
  have power : scale N^1000 = N := by
    rw [scale,← rpow_mul_natCast pos.le]
    norm_num
  have bound : limit N = ⌊scale N^990⌋₊ := by
    rw [limit,scale,← rpow_mul_natCast pos.le]
    norm_num
  have cost := log_room s
  rw [← rpow_def_of_pos pos] at cost
  change _ ≤ scale N at cost
  have big : 10^6 ≤ scale N := le_trans
    (le_mul_of_one_le_right (by norm_num) (one_le_pow₀
      (show (1:ℝ) ≤ 2*cutoff (log N) u by linarith only [s.threshold]))) cost
  have one : 1 ≤ scale N := by linarith only [big]
  have hp := zero_lt_one.trans_le one
  refine ⟨big,power,?_,?_,s.threshold,cost⟩
  · rw [bound]
    have lower : 2 ≤ scale N^10 :=
      le_trans (by linarith only [big] : 2 ≤ scale N)
        (by simpa using pow_le_pow_right₀ one (by decide : 1 ≤ 10))
    have high : 2*(scale N)^980 ≤ (scale N)^990 := by
      rw [show (990:ℕ)=10+980 by rfl,pow_add]
      gcongr
    have le : 1 ≤ (scale N)^980 := one_le_pow₀ one
    linarith only [high,le,Nat.lt_floor_add_one ((scale N)^990)]
  · rw [bound]
    exact Nat.floor_le (by positivity)

#print axioms log_room
#print axioms log_numbers
end Gap287.G23.Reserve
end
