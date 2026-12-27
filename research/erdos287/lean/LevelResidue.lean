import LevelGrid

/-! Exact arithmetic of a deletion at the current top power of p.
The next grid is derived using one common integer numerator. -/

noncomputable section
namespace Gap287.G23.LevelClear
open Finset Five Real
open scoped Classical

variable {p e c q : ℕ} {S T : Finset ℕ} {z : ℤ}

def sites (q : ℕ) (T : Finset ℕ) := T.image (fun k => q*k)
def weight (c : ℕ) (T : Finset ℕ) := ∑ k ∈ T, c/k

theorem sites_cost (qp : 0 < q) (pos : ∀ k ∈ T, 0 < k) (div : ∀ k ∈ T, k ∣ c) :
    ((q*c:ℕ):ℚ) * (∑ n ∈ sites q T, 1/(n:ℚ)) = (weight c T:ℚ) := by
  have inj : Set.InjOn (fun k : ℕ => q*k) ↑T :=
    fun _ _ _ _ eq => Nat.eq_of_mul_eq_mul_left qp eq
  rw [sites,sum_image inj,mul_sum,weight,Nat.cast_sum]
  apply sum_congr rfl
  intro k hk
  have nz : ((q*k:ℕ):ℚ) ≠ 0 := by exact_mod_cast (Nat.mul_pos qp (pos k hk)).ne'
  rw [mul_one_div,div_eq_iff nz]
  have eq : q*c = c/k*(q*k) := by rw [mul_left_comm,Nat.div_mul_cancel (div k hk)]
  exact_mod_cast eq

theorem weight_residue (hp : p.Prime) (unit : ¬ p ∣ c) (prime : ∀ k ∈ T, ¬ p ∣ k)
    (div : ∀ k ∈ T, k ∣ c)
    (target : (∑ k ∈ T, (k:ZMod p)⁻¹) = (c:ZMod p)⁻¹*(z:ZMod p)) :
    (p:ℤ) ∣ z - (weight c T:ℤ) := by
  let : Fact p.Prime := ⟨hp⟩
  have cast : ∀ k ∈ T, ((c/k:ℕ):ZMod p) = (c:ZMod p)*(k:ZMod p)⁻¹ := by
    intro k hk
    have nz : (k:ZMod p) ≠ 0 := fun h => prime k hk ((ZMod.natCast_eq_zero_iff ..).mp h)
    apply mul_right_cancel₀ nz
    rw [mul_assoc,inv_mul_cancel₀ nz,mul_one,← Nat.cast_mul,Nat.div_mul_cancel (div k hk)]
  have nz : (c:ZMod p) ≠ 0 := fun h => unit ((ZMod.natCast_eq_zero_iff ..).mp h)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_natCast,weight,
      Nat.cast_sum,sum_congr rfl cast,← mul_sum,target,← mul_assoc,mul_inv_cancel₀ nz,
      one_mul,sub_self]

theorem descend_grid (hp : p.Prime) (unit : ¬ p ∣ c)
    (old : ((p^(e+1)*c:ℕ):ℚ) * (∑ n ∈ S, 1/(n:ℚ)) = (z:ℚ))
    (sub : sites (p^(e+1)) T ⊆ S)
    (pos : ∀ k ∈ T, 0 < k) (prime : ∀ k ∈ T, ¬ p ∣ k) (div : ∀ k ∈ T, k ∣ c)
    (target : (∑ k ∈ T, (k:ZMod p)⁻¹) = (c:ZMod p)⁻¹*(z:ZMod p)) :
    grid (p^e*c) (S \ sites (p^(e+1)) T) := by
  obtain ⟨w,eq⟩ := weight_residue hp unit prime div target
  refine ⟨w,?_⟩
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero : (p:ℚ) ≠ 0)
  rw [← mul_assoc,← Nat.cast_mul,← Nat.mul_assoc,← pow_succ',sum_sdiff_eq_sub sub,
    mul_sub,old,sites_cost (pow_pos hp.pos _) pos div]
  have rat := congrArg (fun x : ℤ => (x:ℚ)) eq
  push_cast at rat
  exact rat

end Gap287.G23.LevelClear
end
