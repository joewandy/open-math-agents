import G41ClassicalCutoff
import Erdos287.RootDistributionReduction.TypeILogInterval

/-! The logarithmic long factor is restored from uniform prefix bounds.
The same short coefficient applies to all those prefixes. -/
noncomputable section
namespace Gap287.G41.Smooth
open Real Finset Erdos287.PairPrimeMoment
open scoped Classical
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

variable {x y w m : ℝ} {K : ℕ → ℝ} {V : Finset ℕ} {D L Y : ℕ}
  {f a ω : ℕ → ℝ}

theorem Frame.prefix (z : Frame w m D) (hl : 1 ≤ L) (ey : Upper (Y:ℝ) (m+margin w))
    (hs : ∀ t ≤ Y, |∑ u ∈ Ioc L t, a u| ≤ exp (w-14*margin w))
    (hf : f = (fun _ => 1) ∨ f = (fun n : ℕ => log n)) :
    |∑ u ∈ Ioc L Y, a u * f u| ≤ exp (w-13*margin w) := by
  rcases hf with rfl|rfl
  · simp only [mul_one]
    apply (hs Y le_rfl).trans
    apply exp_le_exp.mpr
    unfold margin
    linarith only [z.pos]
  by_cases hly : L ≤ Y
  · let T := exp (w-14*margin w)
    have tp : 0 < T := exp_pos _
    have q (t : ℕ) (_h : L ≤ t) (v : t ≤ Y) : |∑ u ∈ Ioc L t, a u/T| ≤ 2 := by
      rw [← sum_div,abs_div,abs_of_pos tp,div_le_iff₀ tp]
      have c := hs t v
      change _ ≤ T at c
      linarith only [tp,c]
    have lg := log_weighted_prefix_bound _ L Y hl hly q
    simp_rw [div_mul_eq_mul_div] at lg
    rw [← sum_div,abs_div,abs_of_pos tp,div_le_iff₀ tp] at lg
    have yp : (0:ℝ) < Y := by exact_mod_cast hl.trans hly
    have cap := (log_le_log yp ey.le).trans_eq (log_exp _)
    have a : Upper (4*log Y) (margin w) := by
      apply z.toRoom.const
      · exact mul_nonneg (by norm_num) (Real.log_natCast_nonneg _)
      unfold margin at cap
      linarith only [cap,z.top,z.pos]
    exact lg.trans ((a.mul (exp_upper _)).widen (by linarith)).le
  rw [Ioc_eq_empty_of_le (not_le.mp hly).le,sum_empty,abs_zero]
  exact (exp_pos _).le

theorem Packed.rectangle (h : Packed x y K) (c : Capped x y K)
    (z : Strip (log x) m D V (fun n => (ω n:ℂ))) (b : Legal x y V L Y) (hl : 1 ≤ L)
    (e : Upper (Y:ℝ) (m+margin (log x)))
    (hf : f = (fun _ => 1) ∨ f = (fun n : ℕ => log n)) :
    |∑ n ∈ V, ω n * ∑ t ∈ Ioc L Y, f t * K (t*n)| ≤
      exp (log x-13*margin (log x)) := by
  let a := fun t : ℕ => ∑ n ∈ V, ω n * K (t*n)
  have hs (t : ℕ) (ht : t ≤ Y) :
      |∑ u ∈ Ioc L t, a u| ≤ exp (log x-14*margin (log x)) := by
    have et : Upper (t:ℝ) (m+margin (log x)) :=
      ⟨Nat.cast_nonneg _,(Nat.cast_le.mpr ht).trans e.le⟩
    have r := h.sharp c z (b.mono ht) et
    rw [← Real.norm_eq_abs,← Complex.norm_real]
    simp only [a,Complex.ofReal_sum,Complex.ofReal_mul]
    exact r
  have eq : (∑ n ∈ V, ω n * ∑ t ∈ Ioc L Y, f t * K (t*n)) =
      ∑ t ∈ Ioc L Y, a t * f t := by
    simp only [a,mul_sum,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    exact fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [eq]
  exact z.toFrame.prefix hl e hs hf

#print axioms Frame.prefix
#print axioms Packed.rectangle
end Gap287.G41.Smooth
end
