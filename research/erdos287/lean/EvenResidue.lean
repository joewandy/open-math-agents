import EvenCenters
import LevelResidue

/-! Every residue is available on distinct cubical cofactors.
The rational grid drops three digits, then projects back to Q when needed. -/

noncomputable section
namespace Gap287.G23.EvenPower
open Finset Five LevelClear Real
open scoped Classical

variable {N p j c : ℕ} {u : ℝ} {z : ℤ} {T S : Finset ℕ}

theorem Block.supply (h : Block N p j) (s : Scale (log N) u) (z : ZMod (p^3)) :
    ∃ T : Finset ℕ, (∀ k ∈ T, Center N p j u k) ∧ (∑ k ∈ T, (k:ZMod (p^3))⁻¹) = z := by
  obtain ⟨R,good,hits⟩ := enough h.prime (offset N p j) z
  have inj : Function.Injective (fun r : ℕ => r^3) := by
    intro r t eq
    exact le_antisymm ((Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp (le_of_eq eq))
      ((Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp (le_of_eq eq.symm))
  refine ⟨R.image (fun r => r^3),?_,?_⟩
  · intro k hk
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hk
    exact h.center s (good _ hr)
  · rw [sum_image inj.injOn]
    simpa only [Nat.cast_pow] using hits

theorem block_residue (hp : p.Prime) (unit : ¬ p ∣ c) (prime : ∀ k ∈ T, ¬ p ∣ k)
    (div : ∀ k ∈ T, k ∣ c)
    (target : (∑ k ∈ T, (k:ZMod (p^3))⁻¹) = (c:ZMod (p^3))⁻¹*(z:ZMod (p^3))) :
    ((p^3:ℕ):ℤ) ∣ z - (weight c T:ℤ) := by
  have cast : ∀ k ∈ T, ((c/k:ℕ):ZMod (p^3)) = (c:ZMod (p^3))*(k:ZMod (p^3))⁻¹ := by
    intro k hk
    have ku := (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 3)).mpr (prime k hk)
    calc
      _ = ((c/k:ℕ):ZMod (p^3))*((k:ZMod (p^3))*(k:ZMod (p^3))⁻¹) := by
        rw [ZMod.mul_inv_of_unit _ ku,mul_one]
      _ = _ := by rw [← mul_assoc,← Nat.cast_mul,Nat.div_mul_cancel (div k hk)]
  have cu := (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 3)).mpr unit
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_natCast,weight,
    Nat.cast_sum,sum_congr rfl cast,← mul_sum,target,← mul_assoc,ZMod.mul_inv_of_unit _ cu,
    one_mul,sub_self]

theorem Block.grid_step (h : Block N p j) (unit : ¬ p ∣ c)
    (old : ((p^(j+3)*c:ℕ):ℚ) * (∑ n ∈ S, 1/(n:ℚ)) = (z:ℚ))
    (sub : sites (p^(j+3)) T ⊆ S)
    (pos : ∀ k ∈ T, 0 < k) (prime : ∀ k ∈ T, ¬ p ∣ k) (div : ∀ k ∈ T, k ∣ c)
    (target : (∑ k ∈ T, (k:ZMod (p^3))⁻¹) = (c:ZMod (p^3))⁻¹*(z:ZMod (p^3))) :
    grid (nextGrid N p j c) (S \ sites (p^(j+3)) T) := by
  obtain ⟨w,eq⟩ := block_residue h.prime unit prime div target
  apply grid.weaken (D := p^j*c) _ (Nat.dvd_lcm_right _ _)
  refine ⟨w,?_⟩
  have nz := (pow_pos h.prime.pos 3).ne'
  have mul : p^3*(p^j*c) = p^(j+3)*c := by rw [pow_add,mul_comm (p^j) (p^3),Nat.mul_assoc]
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr nz : ((p^3:ℕ):ℚ) ≠ 0)
  rw [← mul_assoc,← Nat.cast_mul,mul,sum_sdiff_eq_sub sub,
    mul_sub,old,sites_cost (pow_pos h.prime.pos _) pos div]
  have rat := congrArg (fun x : ℤ => (x:ℚ)) eq
  push_cast at rat ⊢
  exact rat

end Gap287.G23.EvenPower
end
