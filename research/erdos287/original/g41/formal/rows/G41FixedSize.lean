import G41Extended

/-! Logarithmic budget for the fixed modulus in every transformed coordinate. -/
noncomputable section
namespace Gap287.G41.Setup
open Finset Real
set_option maxHeartbeats 1600000

variable {k v p : ℕ}

theorem upperW (k v : ℕ) (zp : 0 < Z k) : W k v ≤ (Z k)^(Z k) := by
  have count : (wheel k v).card ≤ Z k := by
    apply (card_le_card (show wheel k v ⊆ Icc 2 (Z k) from filter_subset ..)).trans
    rw [Nat.card_Icc]
    omega
  exact (prod_le_pow_card _ _ (Z k) fun _ h =>
    (mem_Icc.mp (mem_filter.mp h).1).2).trans (Nat.pow_le_pow_right zp count)

theorem powerRatio (large : (10:ℝ)^60 ≤ k) :
    (k:ℝ)^(3/2:ℝ) * 3 < (k:ℝ)^(1.6:ℝ) := by
  have kp : 0 < (k:ℝ) := by linarith
  have lg : (3:ℝ)^10 < k := by linarith
  have gain : (3:ℝ) < (k:ℝ)^(1/10:ℝ) := by
    apply (pow_lt_pow_iff_left₀ (by norm_num) (rpow_pos_of_pos kp _).le
      (by decide : (10:ℕ) ≠ 0)).mp
    rw [← rpow_mul_natCast kp.le,show (1/10:ℝ)*↑(10:ℕ) = 1 by norm_num,rpow_one]
    exact lg
  rw [show (1.6:ℝ) = 3/2+1/10 by norm_num,rpow_add kp]
  exact mul_lt_mul_of_pos_left gain (rpow_pos_of_pos kp _)

theorem fixedUpper (size : k = 11 * 2^4079) {A : ℕ}
    (pos : 0 < A) (cap : A < k^(1000*k^3)) (v : ℕ) :
    log ((A * W k v : ℕ):ℝ) < (2:ℝ)^((k:ℝ)^(1.6:ℝ)) := by
  obtain ⟨hk,_,large,_⟩ := sizeFacts size
  have pk : 0 < k := by omega
  have zs := belowZ size
  have zp := (pow_pos pk _).trans_le zs
  have three := (Nat.pow_le_pow_right pk (show 3 ≤ 902*k by omega)).trans zs
  have a : A ≤ Z k ^ (Z k) := by
    apply cap.le.trans
    apply le_trans _ (Nat.pow_le_pow_left zs _)
    rw [← pow_mul]
    apply Nat.pow_le_pow_right pk
    apply le_trans _ (Nat.mul_le_mul_left (902*k) three)
    exact Nat.mul_le_mul_right _ (by omega)
  have total := Nat.mul_le_mul a (upperW k v zp)
  have asReal : ((A * W k v : ℕ):ℝ) ≤ (Z k:ℝ)^(Z k) * (Z k:ℝ)^(Z k) := by
    exact_mod_cast total
  rw [← sq] at asReal
  have high := log_le_log (Nat.cast_pos.mpr (Nat.mul_pos pos (wheelPos ..))) asReal
  rw [log_pow,log_pow] at high
  push_cast at high
  have zr : 2 ≤ (Z k:ℝ) := by
    apply Nat.ofNat_le_cast.mpr
    exact (show 2 ≤ k by omega).trans ((Nat.le_self_pow (by decide : 3 ≠ 0) k).trans three)
  have b : log ((A * W k v : ℕ):ℝ) ≤ (Z k:ℝ)^3 := by
    rw [Nat.cast_mul]
    apply high.trans
    have zpos := Nat.cast_nonneg (α := ℝ) (Z k)
    linarith only [mul_le_mul_of_nonneg_left (log_le_self zpos) zpos,
      mul_le_mul_of_nonneg_right zr (sq_nonneg (Z k:ℝ))]
  have realZ : (Z k:ℝ) ≤ bound k := Nat.floor_le (by unfold bound;positivity)
  apply (b.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) realZ 3)).trans_lt
  unfold bound
  rw [← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  push_cast
  exact rpow_lt_rpow_of_exponent_lt (by norm_num) (powerRatio (by exact_mod_cast large))

#print axioms upperW
#print axioms powerRatio
#print axioms fixedUpper
end Gap287.G41.Setup
