import ThinPool

/-!
Check all inequalities needed for greedy thinning and the subsequent
Fourier correction. Rational masses are compared after embedding into
the reals only for these estimates.
-/

noncomputable section
namespace Gap287.G23.Thinning

open Finset Real
open scoped Classical


open Gap287.G23.Center
open Gap287.G23.DivisorLoss (Window)

variable {m N : ℕ} {S A : Finset ℕ}

theorem cast_mass (S : Finset ℕ) : (mass S:ℝ) = DivisorLoss.mass S := by
  simp only [mass,DivisorLoss.mass,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div]

theorem mass_from_size (h : Window N m) (sub : S ⊆ Icc m N) :
    (#S:ℝ) / N ≤ (mass S:ℝ) := by
  rw [cast_mass]
  calc
    _ = ∑ _i ∈ S, 1/(N:ℝ) := by rw [sum_const,nsmul_eq_mul,mul_one_div]
    _ ≤ _ := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨a,b⟩ := mem_Icc.mp (sub hi)
      exact div_le_div_of_nonneg_left zero_le_one
        (Nat.cast_pos.mpr ((DivisorLoss.window_pos h).trans_le a)) (Nat.cast_le.mpr b)

theorem reserve_small (h : Window N m) (sub : A ⊆ Icc m N)
    (tiny : (#A:ℝ) ≤ (N:ℝ)/1000) : (mass A:ℝ) ≤ 0.004 := by
  have p := DivisorLoss.window_pos h
  rw [cast_mass]
  refine (DivisorLoss.mass_upper p sub).trans ((div_le_iff₀ (Nat.cast_pos.mpr p)).mpr ?_)
  linarith only [h.left,tiny,DivisorLoss.huge h.large]

theorem reserve_wide (h : Window N m) (sub : A ⊆ Icc m N)
    (enough : 8 ≤ #A) : 8/(N:ℚ) ≤ mass A := by
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  exact (div_le_div_of_nonneg_right (by exact_mod_cast enough : (8:ℝ) ≤ #A)
    (Nat.cast_nonneg _)).trans (mass_from_size h sub)

theorem pool_mass (h : Window N m) (tiny : (#A:ℝ) ≤ (N:ℝ)/1000) :
    0.289 ≤ (mass (pool m N A):ℝ) := by
  have p : (0:ℝ) < N := by linarith only [DivisorLoss.huge h.large]
  exact ((le_div_iff₀ p).mpr (pool_size h tiny)).trans
    (mass_from_size h (pool_inside m N A))

theorem target_bounds (h : Window N m) (sub : S ⊆ Icc m N)
    (kept : ∀ n ∈ Icc m N, n ∣ modulus N → n ∈ S)
    (ain : A ⊆ Icc m N) (tiny : (#A:ℝ) ≤ (N:ℝ)/1000) :
    mass A < 1 ∧ 0 ≤ mass S - 1 - mass A/2 ∧
      mass S - 1 - mass A/2 ≤ mass (pool m N A) := by
  obtain ⟨lo,hi⟩ := DivisorLoss.retained h sub kept
  rw [← cast_mass] at lo hi
  have cap := reserve_small h ain tiny
  have a : (0:ℝ) ≤ mass A := Rat.cast_nonneg.mpr (mass_nonneg A)
  refine ⟨(Rat.cast_lt (K := ℝ)).mp ?_,(Rat.cast_nonneg (K := ℝ)).mp ?_,
    (Rat.cast_le (K := ℝ)).mp ?_⟩
  · push_cast
    linarith only [cap]
  · push_cast
    linarith only [lo,cap]
  · push_cast
    linarith only [hi,a,pool_mass h tiny]

#print axioms cast_mass
#print axioms mass_from_size
#print axioms reserve_small
#print axioms reserve_wide
#print axioms pool_mass
#print axioms target_bounds
end Gap287.G23.Thinning
end
