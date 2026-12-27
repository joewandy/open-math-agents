import LevelDefs

/-! Explicit interval and cofactor estimates at the parameter scale. -/

noncomputable section
namespace Gap287.G23.Direct
open Finset Five LevelClear Real
open scoped Classical
variable {N : ℕ} {u : ℝ}

theorem large_log (s : Scale (log N) u) : 10^18 ≤ log N := by
  have e := s.large
  exact le_trans (by nlinarith only [e, sq_nonneg (ell (log N)-10^14)]) s.leads

theorem large_N (s : Scale (log N) u) : 1000 ≤ N := by
  have pos : 0 < N := Nat.pos_of_ne_zero (by intro h; have := s.one; norm_num [h] at this)
  have b : (1000:ℝ) ≤ N := by
    linarith [log_le_sub_one_of_pos (show (0:ℝ) < N by positivity), large_log s]
  exact_mod_cast b

theorem left (s : Scale (log N) u) : 0.32*(N:ℝ) ≤ lo N u := by
  have a : 0.01/u ≤ 0.01 := (div_le_iff₀ s.up).mpr (by linarith [s.min])
  have b : (1000:ℝ) ≤ N := by exact_mod_cast large_N s
  unfold lo
  linarith only [Nat.lt_floor_add_one ((1/3 - 0.01/u)*N),
    mul_le_mul_of_nonneg_right a (Nat.cast_nonneg N), b]

theorem right (s : Scale (log N) u) : (lo N u:ℝ) ≤ (N:ℝ)/3 := by
  have a : 0.01/u ≤ 0.01 := (div_le_iff₀ s.up).mpr (by linarith [s.min])
  have b : 0 ≤ 0.01/u := div_nonneg (by norm_num) s.up.le
  unfold lo
  exact (Nat.floor_le (mul_nonneg (show 0 ≤ 1/3 - 0.01/u by linarith)
    (Nat.cast_nonneg N))).trans (by linarith [mul_nonneg b (Nat.cast_nonneg N)])

theorem room (s : Scale (log N) u) : 2 ≤ lo N u ∧ lo N u + 3 ≤ N := by
  have b : (1000:ℝ) ≤ N := by exact_mod_cast large_N s
  constructor
  · have : (2:ℝ) ≤ lo N u := by linarith [left s]
    exact_mod_cast this
  · have : (lo N u:ℝ) + 3 ≤ N := by linarith [right s]
    exact_mod_cast this

theorem unit_scale {L : ℝ} (one : 1 ≤ L) (deep : 300 ≤ log (ell L)) : Scale L 1 := by
  have lpos : 0 < L := zero_lt_one.trans_le one
  have e : 0 < ell L := by
    have b : 0 ≤ ell L := Real.log_nonneg one
    exact b.lt_of_ne (by intro h; rw [← h, log_zero] at deep; norm_num at deep)
  have h : ell L ≤ a L :=
    log_le_log lpos (le_trans (by linarith : L ≤ 220*L) (Nat.le_ceil _))
  exact ⟨one, deep, le_rfl, le_trans (by norm_num) (deep.trans (log_le_log e h))⟩

theorem unit_three (h : 3 ≤ N) (deep : 300 ≤ log (ell (log N))) :
    Scale (log N) 1 := by
  have b : (3:ℝ) ≤ N := by exact_mod_cast h
  exact unit_scale ((le_log_iff_exp_le (by linarith : (0:ℝ) < N)).mpr
    (by linarith [exp_one_lt_d9])) deep

theorem unit_bound {L : ℝ} (s : Scale L 1) :
    cutoff L 1 < 2*10^35*L*ell L*log (ell L) := by
  have ex : a L ≤ (1.1:ℝ)*ell L := by linarith [s.a_high, s.large]
  have by' : b L ≤ (1.1:ℝ)*log (ell L) := by
    have lift := Real.log_le_log s.ap ex
    rw [Real.log_mul (by norm_num) s.ep.ne'] at lift
    unfold b
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1.1), lift, s.deep]
  have ab := mul_le_mul ex by' s.bp.le (mul_nonneg (by norm_num) s.ep.le)
  have w : width L 1 < 2*10^23*ell L*log (ell L) := by
    have r := Nat.ceil_lt_add_one (show 0 ≤ 10^23*(1:ℝ)^2*a L*b L by
      have := s.ap; have := s.bp; positivity)
    have t := mul_le_mul s.large s.deep (by norm_num) s.ep.le
    unfold width
    linarith only [r, t, ab]
  unfold cutoff
  linarith only [mul_lt_mul_of_pos_left w s.lp]

#print axioms large_log
#print axioms large_N
#print axioms left
#print axioms right
#print axioms room
#print axioms unit_scale
#print axioms unit_three
#print axioms unit_bound
end Gap287.G23.Direct
end
