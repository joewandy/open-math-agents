import G41DoublePoisson

/-! First Poisson truncation with a positive real height. In particular a
height below one sends all nonzero frequencies into the error. -/
noncomputable section
namespace Gap287.G41.Double
open Finset MeasureTheory Erdos287 Erdos287.PairPrimeMoment Erdos287.RatioAverage
open scoped Classical SchwartzMap FourierTransform
attribute [local instance] lcmNeZero
set_option maxHeartbeats 1800000

def tailCost (w : Window) (H : ℝ) (j : ℕ) (L : ℝ) :=
  4 * L⁻¹ * (∫ x : ℝ, ‖iteratedDeriv j (w.ψ : ℝ → ℂ) x‖) * (L/H)^j * H^2

theorem tailBound (w : Window) (x y : Atom) (m n : ℕ) {H : ℝ} (p : 0 < H)
    {j : ℕ} (hj : 2 ≤ j) :
    ‖actual w x y m n - shortFreq w H x y m n‖ ≤ tailCost w H j (period x y) := by
  let f := fun h : ℤ => if h = 0 then 0 else freq w x y m n h
  have fs : Summable f := summable_nonzero_frequency
    (pairDispersionFrequency_summable (true,true) w.ψ x.q y.q x.c y.c m n)
  let A := DIPoisson.finiteFrequencies ⌊H⌋₊
  change ‖(∑' h : ℤ, f h) - ∑ h ∈ A, f h‖ ≤ _
  rw [← fs.sum_add_tsum_subtype_compl A, add_sub_cancel_left]
  let B := {h : ℤ // h ∉ A}
  have large (h : B) : H < |(h.val : ℝ)| := by
    have d : ⌊H⌋₊ < h.val.natAbs :=
      lt_of_not_ge (fun a => h.property ((DIPoisson.mem_finiteFrequencies _ _).mpr a))
    simpa only [Nat.cast_natAbs,Int.cast_abs] using (Nat.floor_lt p.le).mp d
  have nz (h : B) : h.val ≠ 0 := by
    intro e
    have a := large h
    rw [e,Int.cast_zero,abs_zero] at a
    exact p.not_ge a.le
  have L : (0:ℝ) < period x y := by exact_mod_cast periodPos x y
  let W := ∫ u : ℝ, ‖iteratedDeriv j (w.ψ : ℝ → ℂ) u‖
  let K := (period x y:ℝ)⁻¹ * W * ((period x y:ℝ)/H)^j * H^2
  have wz : 0 ≤ W := integral_nonneg (fun _ => norm_nonneg _)
  have kz : 0 ≤ K := by unfold K; positivity
  have pt (h : B) : ‖f h.val‖ ≤ K * ((h.val:ℝ)^2)⁻¹ := by
    rw [show f h.val = freq w x y m n h.val by exact ite_eq_right (nz h),
      freqEq,norm_mul,norm_mul,norm_inv,Complex.norm_natCast]
    apply (mul_le_mul (mul_le_mul_of_nonneg_left
      (schwartz_fourier_tail_bound w.ψ j hj L p (large h)) (by positivity))
        (pairedCRTPhase_norm_le _ _ _ _ _ _ _) (norm_nonneg _) (by positivity)).trans_eq
    unfold K W
    ring
  apply (norm_tsum_le_tsum_norm (fs.norm.subtype (fun h => h ∉ A))).trans
  apply Real.tsum_le_of_sum_le (fun _ => norm_nonneg _)
  intro T
  apply (sum_le_sum (fun h _ => pt h)).trans
  rw [← mul_sum]
  have s : (∑ h ∈ T, ((h.val:ℝ)^2)⁻¹) ≤ 4 := by
    have v := finite_square_reciprocal_nonzero (T.image Subtype.val) (by
      intro v hv
      obtain ⟨h,_,rfl⟩ := mem_image.mp hv
      exact nz h)
    rwa [sum_image Subtype.val_injective.injOn] at v
  apply (mul_le_mul_of_nonneg_left s kz).trans_eq
  unfold K W tailCost
  ring

/-- Normalize against a physical derivative estimate at the actual long scale. -/
theorem tailScale (w : Window) {j : ℕ} {H L E d : ℝ} (h : 0 < H) (l : 0 < L)
    (r : L / (w.M * H) ≤ d)
    (deriv : w.M ^ j * (∫ x : ℝ, ‖iteratedDeriv j (w.ψ : ℝ → ℂ) x‖) ≤ w.M * E) :
    tailCost w H j L ≤ 4 * L⁻¹ * (w.M * E) * d ^ j * H^2 := by
  have mp := w.mp
  have nn : 0 ≤ w.M * E :=
    le_trans (mul_nonneg (pow_nonneg mp.le _)
      (integral_nonneg (fun _ => norm_nonneg _))) deriv
  calc
    _ = 4 * L⁻¹ * (w.M^j * (∫ x : ℝ, ‖iteratedDeriv j (w.ψ : ℝ → ℂ) x‖)) *
        (L / (w.M * H))^j * H^2 := by
      unfold tailCost
      rw [div_pow,div_pow,mul_pow]
      field_simp
    _ ≤ _ := by
      have t := pow_le_pow_left₀ (by positivity : 0 ≤ L / (w.M * H)) r j
      exact mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_left deriv (by positivity)) t (by positivity)
        (mul_nonneg (by positivity) nn)) (by positivity)

#print axioms tailBound
#print axioms tailScale
end Gap287.G41.Double
