import G41HBRanges
import G41HBEntry
import G41PanelReturn

/-! Recover the numerical first-square guards from the actual box, profile
and the scale of the two shifts. The short length is the full support. -/
noncomputable section
namespace Gap287.G41.HB.Dilated
open Finset Real Gap287.G41.Double Detector Detector.Chart Detector.Sheet
open scoped Classical
set_option maxHeartbeats 3200000

variable {k i j M U N r : ℕ} {b : Forms} {Q S R x L : ℝ} {o : Bars (log x)}

theorem signed_ne (g : Setup.Genuine b r) (hi : i ∈ range b.k) (hj : j ∈ range b.k)
    (ne : i ≠ j) : Smooth.signedRoot b i j ≠ 0 := by
  have h : b.h i ≠ b.h j := by
    rcases lt_or_gt_of_ne ne with a|a
    · exact (g.strict hi hj a).1.ne
    exact (g.strict hj hi a).1.ne'
  exact sub_ne_zero.mpr (by exact_mod_cast h : (b.h i:ℤ) ≠ b.h j)

theorem signed_size (h : Marked.Height b.k (log x)) (hi : i ∈ range b.k)
    (hj : j ∈ range b.k) :
    |(Smooth.signedRoot b i j:ℝ)| ≤ exp ((log x)^(0.1:ℝ)) :=
  (targetBound h hi hj).trans (exp_le_exp.mpr (rpow_le_rpow_of_exponent_le h.vp (by norm_num)))

theorem scaled_max (s : Windows.Size x M U N) (h : Marked.Height b.k (log x))
    (xp : 0 < x) (hi : i ∈ range b.k) :
    (b.c i:ℝ)*M ≤ exp (3*log x) := by
  apply (mul_le_mul (slope h hi) s.upper (Nat.cast_nonneg _) (exp_pos _).le).trans
  rw [← log_le_log_iff (by positivity) (exp_pos _),log_mul (exp_pos _).ne' (by positivity),
    log_mul (by norm_num) xp.ne',log_exp,log_exp]
  have a := rpow_le_rpow_of_exponent_le h.vp (by norm_num : (0.005:ℝ) ≤ 1)
  rw [rpow_one] at a
  linarith only [a,Rates.large (Windows.rates h),log_le_self (by norm_num : (0:ℝ) ≤ 256)]

theorem survives (g : Binding.Profile o Q S R L N) :
    S*Rates.tolerance (log x) ≤ N := by
  have np : 0 < (N:ℝ) := Nat.cast_pos.mpr g.np
  have sp := g.sp
  rw [Rates.tolerance,← log_le_log_iff (by positivity) np,log_mul sp.ne' (exp_pos _).ne',log_exp]
  linarith only [g.column,g.all,o.split,o.positive]

theorem moving_guard (s : Windows.Size x M U N) (g : Binding.Profile o Q S R L N) :
    S*R*Rates.guard (log x) ≤ L := by
  have sp := g.sp
  have rp := g.rp
  rw [Rates.guard,← log_le_log_iff (by positivity) g.mp,
    log_mul (by positivity) (exp_pos _).ne',log_mul sp.ne' rp.ne',log_exp]
  have mass := g.mass
  unfold gap at mass
  linarith only [s.hi,g.all,o.split,o.high,o.positive,mass]

theorem inner_scale (s : Windows.Size x M U N) (g : Binding.Profile o Q S R L N) :
    1 ≤ R ∧ log R ≤ log x := by
  refine ⟨?_,by linarith only [s.lo,g.column,o.high,o.positive]⟩
  rw [← log_le_log_iff zero_lt_one g.rp,log_one]
  linarith only [s.hi,g.column,o.split,o.low,o.positive]

#print axioms signed_ne
#print axioms signed_size
#print axioms scaled_max
#print axioms survives
#print axioms moving_guard
#print axioms inner_scale
end Gap287.G41.HB.Dilated
end
