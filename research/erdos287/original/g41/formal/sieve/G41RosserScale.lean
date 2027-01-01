import G41RosserProfile
import G41RosserExtension

/-! Existence of a positive scale that normalizes the limits of the two
curves. The value of that scale is identified by a discrete comparison. -/
noncomputable section
namespace Gap287.G41.Rosser
open Real Set Price MeasureTheory Filter
open scoped Topology
set_option maxHeartbeats 2200000

variable {C : Curves} {c x y : ℝ}

theorem GlobalLaw.positive (e : GlobalLaw C) (h : 1 ≤ x) : 0.5 ≤ C.U x := by
  have step : 1 < log 3 := (lt_log_iff_exp_lt (by norm_num)).mpr (by linarith only [expHi])
  have lo : 0.5 ≤ C.L 4 := by linarith only [e.four,step]
  rcases le_total x 4 with hx|hx
  · exact lo.trans ((e.gap (by norm_num : (1:ℝ) ≤ 4)).trans (e.anti true h hx))
  have t : -C.L x ≤ -C.L 4 := e.anti false (by norm_num) hx
  exact lo.trans ((neg_le_neg_iff.mp t).trans (e.gap h))

theorem GlobalLaw.normalize (e : GlobalLaw C) : ∃ c, Normalized C c := by
  let f (x : ℝ) := C.U (max 1 x)
  have lo (x : ℝ) : 0.5 ≤ f x := e.positive (le_max_left ..)
  have mono : Antitone f := fun _ _ h => e.anti true (le_max_left ..) (max_le_max_left _ h)
  have fp : 0 < (⨅ x : ℝ, f x) := lt_of_lt_of_le (by norm_num : (0:ℝ) < 0.5) (le_ciInf lo)
  have t : Tendsto C.U atTop (𝓝 (⨅ x : ℝ, f x)) := by
    apply (tendsto_atTop_ciInf mono ⟨0.5,forall_mem_range.mpr lo⟩).congr'
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    exact congrArg C.U (max_eq_right hx)
  refine ⟨(⨅ x : ℝ, f x)⁻¹,e,inv_pos.mpr fp,?_⟩
  simpa only [inv_mul_cancel₀ fp.ne'] using t.const_mul ((⨅ x : ℝ, f x)⁻¹)

theorem fullNormalization : ∃ c, Normalized full c := fullLaw.normalize

#print axioms GlobalLaw.positive
#print axioms GlobalLaw.normalize
#print axioms fullNormalization
end Gap287.G41.Rosser
