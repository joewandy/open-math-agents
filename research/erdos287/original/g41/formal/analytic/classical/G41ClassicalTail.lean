import Erdos287.RootDistributionReduction.ModerateTypeI.SchwartzTail

/-! Adapted from the square-reciprocal and periodic tails in
DITail/SquareTail.lean and ModerateTypeI/SchwartzTail.lean at 5c8d4de.
The real cutoff can be below one, including an empty frequency set.
We retain H² in the estimate and use an absolute tail bound. -/
noncomputable section
namespace Gap287.G41.Smooth
open Finset MeasureTheory Erdos287 Erdos287.PairPrimeMoment
open scoped SchwartzMap FourierTransform
set_option maxHeartbeats 2300000

theorem any_square_tail (H : ℕ) :
    (∑' h : {h : ℤ // H < h.natAbs}, ((h.val : ℝ) ^ 2)⁻¹) ≤ 4 := by
  apply Real.tsum_le_of_sum_le (fun _ ↦ by positivity)
  intro S
  let M := max H (S.sup (fun h ↦ h.val.natAbs))
  have hmaps : ∀ h ∈ S, h.val.natAbs ∈ Ioc H M := by
    intro h hh
    exact mem_Ioc.mpr ⟨h.property, (le_sup (f := fun h ↦ h.val.natAbs) hh).trans (le_max_right _ _)⟩
  have hfiber (n : ℕ) : (S.filter (fun h ↦ h.val.natAbs = n)).card ≤ 2 := by
    calc
      _ ≤ ({(n : ℤ), -(n : ℤ)} : Finset ℤ).card := by
        apply card_le_card_of_injOn (fun h ↦ h.val)
        · intro h hh
          have hab := (mem_filter.mp hh).2
          have he : h.val.natAbs = ((n : ℤ)).natAbs := by simpa using hab
          rcases Int.natAbs_eq_natAbs_iff.mp he with he | he <;> simp [he]
        · exact fun _ _ _ _ hh ↦ Subtype.ext hh
      _ ≤ 2 := card_le_two
  calc
    _ = ∑ h ∈ S, ((h.val.natAbs : ℝ) ^ 2)⁻¹ := by
      apply sum_congr rfl
      intro h hh
      simp only [Nat.cast_natAbs, Int.cast_abs, sq_abs]
    _ = ∑ n ∈ Ioc H M, ∑ _h ∈ S with _h.val.natAbs = n, ((n : ℝ) ^ 2)⁻¹ :=
      (sum_fiberwise_of_maps_to' hmaps (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹)).symm
    _ ≤ ∑ n ∈ Ioc H M, 2 * ((n : ℝ) ^ 2)⁻¹ := by
      apply sum_le_sum
      intro n hn
      simp only [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfiber n) (by positivity)
    _ = 2 * (∑ n ∈ Ioc H M, ((n : ℝ) ^ 2)⁻¹) := (mul_sum _ _ _).symm
    _ ≤ 2 * (∑ n ∈ Ioc 0 (max 1 M), ((n:ℝ)^2)⁻¹) :=
      mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
        (Ioc_subset_Ioc (Nat.zero_le _) (le_max_right _ _)) (by intros; positivity)) (by norm_num)
    _ ≤ 4 := by
      have z := sum_Ioc_inv_sq_le_sub (α := ℝ) (by decide : (1:ℕ) ≠ 0) (le_max_left 1 M)
      have e : Ioc 0 (max 1 M) = insert 1 (Ioc 1 (max 1 M)) := by
        ext i
        simp only [mem_Ioc,mem_insert]
        omega
      rw [e,sum_insert (by simp)]
      norm_num at z ⊢
      linarith only [z,show 0 ≤ (max (1:ℝ) (M:ℝ))⁻¹ by positivity]

theorem any_periodic_tail (ψ : 𝓢(ℝ, ℂ)) (Y q : ℕ) [NeZero q]
    (F : ZMod q → ℂ) (hψ : ∀ x : ℝ, x < 0 ∨ (Y : ℝ) < x → ψ x = 0)
    (j : ℕ) (hj : 2 ≤ j) {H : ℝ} (hH0 : 0 < H) :
    ‖(∑ u ∈ Icc 0 Y, ψ u * F (u : ZMod q)) -
      ∑ h ∈ DIPoisson.finiteFrequencies ⌊H⌋₊, periodicSchwartzFrequency ψ q F h‖ ≤
      4 * (q : ℝ)⁻¹ * (∫ x : ℝ, ‖iteratedDeriv j (ψ : ℝ → ℂ) x‖) *
        ((q : ℝ) / H) ^ j * H ^ 2 * ∑ z : ZMod q, ‖F z‖ := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hi0 : 0 ≤ ∫ x : ℝ, ‖iteratedDeriv j (ψ : ℝ → ℂ) x‖ := integral_nonneg (fun x ↦ norm_nonneg _)
  let K := (q : ℝ)⁻¹ * (∫ x : ℝ, ‖iteratedDeriv j (ψ : ℝ → ℂ) x‖) *
    ((q : ℝ) / H) ^ j * H ^ 2 * ∑ z : ZMod q, ‖F z‖
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hp (h : {h : ℤ // ⌊H⌋₊ < h.natAbs}) :
      ‖periodicSchwartzFrequency ψ q F h.val‖ ≤ K * ((h.val : ℝ) ^ 2)⁻¹ := by
    have ht : H < |(h.val : ℝ)| := by
      have ht' : H < (h.val.natAbs : ℝ) := (Nat.floor_lt hH0.le).mp h.property
      simpa only [Nat.cast_natAbs, Int.cast_abs] using ht'
    have hsum : ‖∑ z : ZMod q, ZMod.stdAddChar ((h.val : ZMod q) * z) * F z‖ ≤ ∑ z : ZMod q, ‖F z‖ := by
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro z hz
      rw [norm_mul, Kloosterman.stdAddChar_norm, one_mul]
    rw [periodicSchwartzFrequency, norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
    apply (mul_le_mul
      (mul_le_mul_of_nonneg_left (schwartz_fourier_tail_bound ψ j hj hq hH0 ht) (by positivity))
      hsum (norm_nonneg _) (by positivity)).trans_eq
    dsimp only [K]
    ring
  have hs : Summable (fun h : {h : ℤ // ⌊H⌋₊ < h.natAbs} ↦ ((h.val : ℝ) ^ 2)⁻¹) := by
    have hh : Summable (fun h : ℤ ↦ ((h : ℝ) ^ 2)⁻¹) := by
      simpa only [one_div] using (Real.summable_one_div_int_pow.mpr (by norm_num : 1 < (2 : ℕ)))
    exact hh.subtype _
  calc
    _ ≤ ∑' h : {h : ℤ // ⌊H⌋₊ < h.natAbs}, ‖periodicSchwartzFrequency ψ q F h.val‖ :=
      periodicSchwartz_truncation_norm ψ Y q F hψ _
    _ ≤ ∑' h : {h : ℤ // ⌊H⌋₊ < h.natAbs}, K * ((h.val : ℝ) ^ 2)⁻¹ :=
      ((periodicSchwartzFrequency_summable_norm ψ q F).subtype _).tsum_le_tsum hp (hs.mul_left K)
    _ = K * ∑' h : {h : ℤ // ⌊H⌋₊ < h.natAbs}, ((h.val : ℝ) ^ 2)⁻¹ := tsum_mul_left
    _ ≤ K * 4 := mul_le_mul_of_nonneg_left (any_square_tail _) hK
    _ = _ := by dsimp only [K]; ring

#print axioms any_square_tail
#print axioms any_periodic_tail
end Gap287.G41.Smooth
end
