import PoolScale

/-! Every point of the exact interval meets both size restrictions.
The progression has the required divisibility for each cofactor. -/
namespace Gap287.G23.DoublePool
open Finset

structure Good (Y u p : ℕ) : Prop where
  lower : Y ≤ u*p^2
  upper : 10*u*p^2 ≤ 11*Y
  big : 2^(3*(2*u+4)) < p
  small : p < 2^(2*s u)

variable {Y u p k j : ℕ}

theorem clears (hj : 1 ≤ j) (le : j ≤ u) : j ∣ D u :=
  Finset.dvd_lcm (f:=id) (mem_Icc.mpr ⟨hj,le⟩)

theorem candidate_step (u k : ℕ) : H u ∣ candidate u k - 1 := by
  rw [candidate,value,Nat.add_sub_cancel_left]
  exact dvd_mul_left _ _

theorem candidate_clears (hj : 1 ≤ j) (le : j ≤ u) (k : ℕ) :
    j*2^(s u) ∣ candidate u k - 1 :=
  (mul_dvd_mul_right (clears hj le) _).trans (candidate_step u k)

theorem candidate_strict (u : ℕ) : StrictMono (candidate u) := value_strict (step_pos _)

theorem candidate_big (hu : 40 ≤ u) (hk : 1 ≤ k) : 2^(3*(2*u+4)) < candidate u k := by
  have le : 3*(2*u+4) ≤ s u := by unfold s; omega
  calc
    _ ≤ 2^(s u) := Nat.pow_le_pow_right (by decide) le
    _ ≤ H u := step_lower _
    _ ≤ k*H u := Nat.le_mul_of_pos_left _ hk
    _ < candidate u k := by unfold candidate value; omega

theorem square_small (hu : 40 ≤ u) (hi : Y < 2^(18*(u+1)))
    (upper : 10*u*p^2 ≤ 11*Y) : p < 2^(9*(u+1)) := by
  have le : 11*p^2 ≤ 10*u*p^2 := Nat.mul_le_mul_right _ (by omega)
  have sub : p^2 ≤ Y := Nat.le_of_mul_le_mul_left (le.trans upper) (by decide : 0 < 11)
  have small : p^2 < (2^(9*(u+1)))^2 := by
    rw [← pow_mul,show 9*(u+1)*2 = 18*(u+1) by omega]
    exact sub.trans_lt hi
  exact (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp small

theorem window_good (hu : 40 ≤ u) (lo : 2^(18*u) ≤ Y) (hi : Y < 2^(18*(u+1)))
    (hk : k ∈ window Y u (H u)) : Good Y u (candidate u k) := by
  obtain ⟨low,up⟩ := (window_iff (by omega) (scale_gap lo) (step_pos u)).mp hk
  have one := (first_pos _ _ _).trans (mem_Ico.mp hk).1
  have le : 9*(u+1) ≤ 2*s u := by unfold s; omega
  exact ⟨low,up,candidate_big hu one,
    (square_small hu hi up).trans_le (Nat.pow_le_pow_right (by decide) le)⟩

theorem good_iff (hu : 40 ≤ u) (lo : 2^(18*u) ≤ Y) (hi : Y < 2^(18*(u+1))) :
    Good Y u (candidate u k) ↔ k ∈ window Y u (H u) := by
  refine ⟨fun h => ?_, window_good hu lo hi⟩
  exact (window_iff (by omega) (scale_gap lo) (step_pos _)).mpr ⟨h.lower,h.upper⟩

#print axioms clears
#print axioms candidate_step
#print axioms candidate_clears
#print axioms candidate_strict
#print axioms candidate_big
#print axioms square_small
#print axioms window_good
#print axioms good_iff
end Gap287.G23.DoublePool
