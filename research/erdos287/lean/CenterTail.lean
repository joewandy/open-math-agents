import FourierBound

/-!
Absolute Fourier weights and the tail beyond N/16. A real displacement
bound gives exponential decay for one site and for any subset of sites.
-/

noncomputable section
namespace Gap287.G23.Center

open Finset Real
open scoped Classical


def mass (A : Finset ℕ) : ℚ := ∑ n ∈ A, (n:ℚ)⁻¹

def factor (z : ℤ) (n : ℕ) : ℝ := |Real.cos (Real.pi*(z:ℝ)/n)|

def tail (Q N : ℕ) [NeZero Q] (A : Finset ℕ) : ℝ :=
  ∑ z : ZMod Q with (N:ℝ)/16 < |(z.valMinAbs:ℝ)|, ∏ n ∈ A, factor z.valMinAbs n

theorem factor_nonneg (z : ℤ) (n : ℕ) : 0 ≤ factor z n := abs_nonneg _

theorem factor_one (z : ℤ) (n : ℕ) : factor z n ≤ 1 := abs_cos_le_one _

theorem shift_factor (z : ℤ) (n : ℕ) (m : ℤ) :
    factor z n = |cos (π*((z:ℝ)/n-m))| := by
  rw [factor,show π*((z:ℝ)/n-m) = π*(z:ℝ)/n - m*π by ring,
    cos_sub_int_mul_pi,abs_mul,abs_neg_one_zpow,one_mul]

theorem factor_bound {z : ℤ} {N n : ℕ} {B : ℝ} (pos : 0 < n) (le : n ≤ N)
    (bp : 0 ≤ B) (far : ∀ m : ℤ, B ≤ |(z:ℝ) - m*(n:ℝ)|) :
    factor z n ≤ Real.exp (-2*(B/N)^2) := by
  have np : (0:ℝ) < n := Nat.cast_pos.mpr pos
  let m := round ((z:ℝ)/n)
  have dist : B/N ≤ |(z:ℝ)/n - m| := by
    calc
      _ ≤ B/n := div_le_div_of_nonneg_left bp np (Nat.cast_le.mpr le)
      _ ≤ |(z:ℝ) - m*(n:ℝ)|/n := div_le_div_of_nonneg_right (far m) np.le
      _ = |((z:ℝ) - m*(n:ℝ))/n| := by rw [abs_div,abs_of_pos np]
      _ = _ := by congr 1; field_simp
  have lower := pow_le_pow_left₀ (div_nonneg bp (Nat.cast_nonneg N)) dist 2
  rw [sq_abs] at lower
  rw [shift_factor z n m]
  refine (Rect.cosine_bound (abs_sub_round ((z:ℝ)/n))).trans (exp_le_exp.mpr ?_)
  exact mul_le_mul_of_nonpos_left lower (by norm_num)

theorem product_bound {z : ℤ} {N : ℕ} {A D : Finset ℕ} {B : ℝ}
    (sub : D ⊆ A) (data : ∀ n ∈ D, 0 < n ∧ n ≤ N) (bp : 0 ≤ B)
    (far : ∀ n ∈ D, ∀ m : ℤ, B ≤ |(z:ℝ) - m*(n:ℝ)|) :
    (∏ n ∈ A, factor z n) ≤ Real.exp (-2*(B/N)^2*(#D:ℝ)) := by
  calc
    _ ≤ ∏ n ∈ D, factor z n := prod_le_prod_of_subset_of_le_one sub
      (fun n _ => factor_nonneg z n) (fun n _ _ => factor_one z n)
    _ ≤ ∏ _n ∈ D, exp (-2*(B/N)^2) := prod_le_prod
      (fun n _ => factor_nonneg z n)
      (fun n h => factor_bound (data n h).1 (data n h).2 bp (far n h))
    _ = _ := by rw [prod_const,← exp_nat_mul,mul_comm (#D:ℝ)]

theorem product_count {z : ℤ} {N : ℕ} {A D : Finset ℕ} {B M : ℝ}
    (sub : D ⊆ A) (data : ∀ n ∈ D, 0 < n ∧ n ≤ N) (bp : 0 ≤ B)
    (far : ∀ n ∈ D, ∀ m : ℤ, B ≤ |(z:ℝ) - m*(n:ℝ)|) (count : M ≤ (#D:ℝ)) :
    (∏ n ∈ A, factor z n) ≤ Real.exp (-2*(B/N)^2*M) := by
  refine (product_bound sub data bp far).trans (exp_le_exp.mpr ?_)
  exact mul_le_mul_of_nonpos_left count
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))

#print axioms factor_nonneg
#print axioms factor_one
#print axioms shift_factor
#print axioms factor_bound
#print axioms product_bound
#print axioms product_count
end Gap287.G23.Center
end
