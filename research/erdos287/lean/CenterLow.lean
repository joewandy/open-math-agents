import CenterWave

/-!
For small frequencies the real part is nonnegative. At equality in
the low-frequency cutoff we still use the central, nonnegative estimate.
-/

noncomputable section
namespace Gap287.G23.Center

open Finset Real
open scoped Classical


variable {N n : ℕ} {z d : ℝ}

theorem low_site (np : 0 < N) (large : N ≤ 4*n) (low : |z| ≤ (N:ℝ)/16) :
    0 ≤ cos (π*z/n) := by
  have h : (N:ℝ) ≤ 4*n := by exact_mod_cast large
  have nz : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  apply cos_nonneg_of_mem_Icc
  apply abs_le.mp
  rw [abs_div,abs_mul,abs_of_pos pi_pos,abs_of_pos nz]
  apply (div_le_iff₀ nz).mpr
  calc
    _ ≤ π*((n:ℝ)/2) := mul_le_mul_of_nonneg_left (by linarith) pi_pos.le
    _ = _ := by ring

theorem low_shift (np : 0 < N) (low : |z| ≤ (N:ℝ)/16) (near : |d| ≤ 4/(N:ℝ)) :
    0 ≤ cos (2*π*z*d) := by
  have npos : (0:ℝ) < N := Nat.cast_pos.mpr np
  have zd : |z| * |d| ≤ (1:ℝ)/4 := by
    refine (mul_le_mul low near (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
    field_simp
    norm_num
  apply cos_nonneg_of_mem_Icc
  apply abs_le.mp
  rw [mul_assoc (2*π),abs_mul,abs_of_pos (show 0 < 2*π by positivity),abs_mul]
  calc
    _ ≤ 2*π*(1/4) := mul_le_mul_of_nonneg_left zd (by positivity)
    _ = _ := by ring

variable {Q : ℕ} [NeZero Q] {A : Finset ℕ} {x : ℚ} {k : ℤ}

theorem mode_low (np : 0 < N) (dvd : ∀ n ∈ A, n ∣ Q) (large : ∀ n ∈ A, N ≤ 4*n)
    (grid : (Q:ℚ)*x = k) (near : |(mass A:ℝ)/2 - (x:ℝ)| ≤ 4/(N:ℝ))
    (u : ZMod Q) (low : |(u.valMinAbs:ℝ)| ≤ (N:ℝ)/16) :
    0 ≤ (Rect.mode A (residue Q) (k:ZMod Q) u).re := by
  rw [mode_real u dvd grid]
  exact mul_nonneg (low_shift np low near)
    (prod_nonneg fun n h => low_site np (large n h) low)

theorem sum_floor (N : ℕ) (f g : ZMod Q → ℝ) (zero : f 0 = 1)
    (center : ∀ u, |(u.valMinAbs:ℝ)| ≤ (N:ℝ)/16 → 0 ≤ f u) (cost : ∀ u, -g u ≤ f u) :
    1 - (∑ u : ZMod Q with (N:ℝ)/16 < |(u.valMinAbs:ℝ)|, g u) ≤ ∑ u, f u := by
  let p (u : ZMod Q) := (N:ℝ)/16 < |(u.valMinAbs:ℝ)|
  have mem : (0:ZMod Q) ∈ univ.filter (fun u => ¬p u) := by
    refine mem_filter.mpr ⟨mem_univ _,not_lt.mpr ?_⟩
    rw [ZMod.valMinAbs_zero,Int.cast_zero,abs_zero]
    positivity
  have low : 1 ≤ ∑ u : ZMod Q with ¬p u, f u := by
    rw [← zero]
    exact single_le_sum (fun u hu => center u (le_of_not_gt (mem_filter.mp hu).2)) mem
  have high : -(∑ u : ZMod Q with p u, g u) ≤ ∑ u : ZMod Q with p u, f u := by
    rw [← sum_neg_distrib]
    exact sum_le_sum (fun u _ => cost u)
  rw [← sum_filter_add_sum_filter_not univ p f,sub_eq_add_neg,add_comm 1]
  exact add_le_add high low

theorem sum_lower (np : 0 < N) (dvd : ∀ n ∈ A, n ∣ Q) (large : ∀ n ∈ A, N ≤ 4*n)
    (grid : (Q:ℚ)*x = k) (near : |(mass A:ℝ)/2 - (x:ℝ)| ≤ 4/(N:ℝ)) :
    1 - tail Q N A ≤ (∑ u : ZMod Q, Rect.mode A (residue Q) (k:ZMod Q) u).re := by
  rw [Complex.re_sum]
  refine sum_floor N (fun u => (Rect.mode A (residue Q) (k:ZMod Q) u).re)
    (fun u => ∏ n ∈ A, factor u.valMinAbs n) ?_ (mode_low np dvd large grid near) ?_
  · rw [Rect.mode_zero,Complex.one_re]
  · intro u
    rw [← mode_abs u dvd grid]
    exact (abs_le.mp (Complex.abs_re_le_norm _)).1

#print axioms low_site
#print axioms low_shift
#print axioms mode_low
#print axioms sum_floor
#print axioms sum_lower
end Gap287.G23.Center
end
