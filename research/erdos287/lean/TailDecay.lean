import TailIncidence
import TailCount
import CenterTail

/-! The code size and the Fourier decay depend on the same count. -/
noncomputable section
namespace Gap287.G23.Tail

open Finset Real
open scoped Classical
variable {N T : ℕ} {H B : ℝ} {A J : Finset ℕ}

structure Size (N T : ℕ) (H : ℝ) : Prop where
  hn : 100 ≤ N
  tp : 0 < T
  cap : T ≤ N
  hp : 100 ≤ H
  log : 2*Real.log N ≤ H
  sq : 640*Real.log N ≤ H^2

theorem weights {z : ℤ} {t : ℕ} (b : Size N T H)
    (sizes : ∀ n ∈ A, 0 < n ∧ n ≤ N)
    (count : (t:ℝ)*H^4/2 ≤ #(bad A z ((N:ℝ)/(8*H)))) :
    (∏ n ∈ A, Center.factor z n) ≤ ((N:ℝ)^(10*t))⁻¹ := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from lt_of_lt_of_le (by decide) b.hn)
  have hp : 0 < H := by linarith [b.hp]
  let B := (N:ℝ)/(8*H)
  let D := bad A z B
  have sub : D ⊆ A := filter_subset _ _
  have far : ∀ n ∈ D, ∀ m : ℤ, B ≤ |(z:ℝ) - m*(n:ℝ)| := by
    intro n nd m
    by_contra! h
    apply (mem_filter.mp nd).2
    refine ⟨(m*(n:ℤ)), dvd_mul_left _ _, ?_⟩
    simpa only [Int.cast_mul, Int.cast_natCast] using h
  have bb : 0 ≤ B := by unfold B; positivity
  refine (Center.product_count sub (fun n h => sizes n (sub h)) bb far count).trans ?_
  rw [← Real.exp_log (show 0 < (N:ℝ)^(10*t) by positivity),
    ← Real.exp_neg, Real.log_pow, Real.exp_le_exp]
  push_cast
  calc
    _ = -(t:ℝ)*H^2/64 := by unfold B; field_simp; ring
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left b.sq (Nat.cast_nonneg (α := ℝ) t)]


def coded {Q : ℕ} [NeZero Q] (N t : ℕ) (z : ZMod Q) : Prop :=
  ∃ w : ℕ × ℤ × ℤ,
      w ∈ Icc 1 (N^t) ×ˢ Icc (-((N^t:ℕ):ℤ)) ((N^t:ℕ):ℤ) ×ˢ Icc (-(N:ℤ)) (N:ℤ) ∧
      (w.1:ℤ)*(z.valMinAbs+w.2.2) = Q*w.2.1

theorem Frame.estimate [NeZero T.lcmUpto] (s : Frame N T H A J) (b : Size N T H)
    (z : ZMod T.lcmUpto) (cut : (N:ℝ)/16 < |(z.valMinAbs:ℝ)|) :
    ∃ t ∈ Icc 1 N, coded N t z ∧
      (∏ n ∈ A, Center.factor z.valMinAbs n) ≤ ((N:ℝ)^(10*t))⁻¹ := by
  have hn : 1 ≤ N := le_trans (by decide) b.hn
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  have hp : 0 < H := by linarith [b.hp]
  let B := (N:ℝ)/(8*H)
  have bp : 0 < B := by unfold B; positivity
  have narrow : B ≤ (N:ℝ)/16 := by
    unfold B
    exact div_le_div_of_nonneg_left hn'.le (by norm_num) (by linarith [b.hp])
  have bh : 2*B ≤ (N:ℝ)/(2*H) := by
    unfold B
    field_simp
    norm_num
  obtain ⟨y, close, nearby⟩ := s.anchor hn bp (by linarith) z.valMinAbs
  obtain ⟨yp, yn, dist⟩ := lift z cut narrow close
  obtain ⟨d, pd, dm, dv⟩ := code_multiplier b.cap b.tp y
  have miss : 1 ≤ #(missing T y) := by
    by_contra! h
    have h0 : #(missing T y) = 0 := by omega
    rw [h0, pow_zero] at dm
    rw [show d = 1 by omega, one_mul] at dv
    exact yn.not_ge (Nat.le_of_dvd yp dv)
  exact ⟨_, mem_Icc.mpr ⟨miss, (missing_count y).trans b.cap⟩,
    code z pd dm yn dist dv,
    weights b s.sizes (s.payment (by linarith [b.hp]) b.log bh nearby)⟩

#print axioms weights
#print axioms Frame.estimate
end Gap287.G23.Tail
end
