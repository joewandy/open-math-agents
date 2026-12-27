import CenterTail

/-!
A modular hit lifts to equality of rational masses because both compared
numbers lie in the same half-open interval of length one.
-/

noncomputable section
namespace Gap287.G23.Center

open Finset Real
open scoped Classical


def residue (Q n : ℕ) : ZMod Q := ((Q/n:ℕ):ZMod Q)

variable {Q : ℕ} {A W : Finset ℕ} {x : ℚ} {k : ℤ}

theorem mass_nonneg (A : Finset ℕ) : 0 ≤ mass A :=
  sum_nonneg (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))

theorem mass_mono (sub : W ⊆ A) : mass W ≤ mass A :=
  sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))

theorem mass_scaled (dvd : ∀ n ∈ W, n ∣ Q) :
    (Q:ℚ)*mass W = ((∑ n ∈ W, ((Q/n:ℕ):ℤ):ℤ):ℚ) := by
  rw [mass,mul_sum,Int.cast_sum]
  refine sum_congr rfl fun n hn => ?_
  rw [Int.cast_natCast,Nat.cast_div_charZero (dvd n hn),div_eq_mul_inv]

theorem residue_zero (hit : ∑ n ∈ W, residue Q n = (k:ZMod Q)) :
    (Q:ℤ) ∣ (∑ n ∈ W, ((Q/n:ℕ):ℤ))-k := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  rw [Int.cast_sub,Int.cast_sum]
  simp only [Int.cast_natCast]
  exact sub_eq_zero.mpr hit

theorem exact_hit [NeZero Q] (dvd : ∀ n ∈ A, n ∣ Q)
    (cap : mass A < 1) (grid : (Q:ℚ)*x = k) (lo : 0 ≤ x) (hi : x ≤ mass A)
    (sub : W ⊆ A) (hit : ∑ n ∈ W, residue Q n = (k:ZMod Q)) :
    mass W = x := by
  obtain ⟨j,hj⟩ := residue_zero hit
  have qp : (0:ℚ) < Q := Nat.cast_pos.mpr (NeZero.pos Q)
  have diff : mass W - x = (j:ℚ) := by
    apply mul_left_cancel₀ qp.ne'
    rw [mul_sub,grid,mass_scaled (fun n h => dvd n (sub h))]
    simpa only [Int.cast_sub,Int.cast_mul,Int.cast_natCast] using
      congrArg (fun a : ℤ => (a:ℚ)) hj
  have low : (-1:ℤ) < j := by
    have h : (-1:ℚ) < j := by linarith only [diff,cap,hi,mass_nonneg W]
    exact_mod_cast h
  have high : j < (1:ℤ) := by
    have h : (j:ℚ) < 1 := by linarith only [diff,cap,lo,mass_mono sub]
    exact_mod_cast h
  rw [show j = 0 by omega,Int.cast_zero] at diff
  exact sub_eq_zero.mp diff

#print axioms mass_nonneg
#print axioms mass_mono
#print axioms mass_scaled
#print axioms residue_zero
#print axioms exact_hit
end Gap287.G23.Center
end
