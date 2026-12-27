import EvenSmall
import Word

/-! Every four consecutive integers contain an even unit when p ≥ 5.
A distinct unit increment per block then suffices for all residues. -/

noncomputable section
namespace Gap287.G23.EvenPower
open Finset
open scoped Classical

variable {p : ℕ}

theorem choose_even (big : 5 ≤ p) (t : ℕ) :
    ∃ r, t < r ∧ r ≤ t+4 ∧ ¬ p ∣ r ∧ 2 ∣ r := by
  let a := 2*(t/2+1)
  have low : t < a := by unfold a; omega
  have up : a+2 ≤ t+4 := by unfold a; omega
  have even : 2 ∣ a := Nat.dvd_mul_right _ _
  by_cases dv : p ∣ a
  · refine ⟨a+2,by omega,up,?_,by omega⟩
    intro bad
    have := Nat.le_of_dvd (by decide : 0 < 2) ((Nat.dvd_add_iff_right dv).mpr bad)
    omega
  · exact ⟨a,low,by omega,dv,even⟩

theorem large (hp : p.Prime) (big : 5 ≤ p) (s : ℕ) : Reach p s := by
  let : NeZero (p^3) := ⟨(pow_pos hp.pos _).ne'⟩
  choose f low high unit even using fun i : ℕ => choose_even big (s+4*i)
  have strict : StrictMono f := by
    intro i j lt
    exact (high i).trans_lt (lt_of_le_of_lt (by omega) (low j))
  let P := (range (p^3)).image f
  have valid : ∀ r ∈ P, Root p s r := by
    intro r hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    have lt := mem_range.mp hi
    have wide : span p = 4*p^3 := by simp [span,show p ≠ 2 by omega,show p ≠ 3 by omega]
    refine ⟨(show s ≤ s+4*i by omega).trans_lt (low i),?_,unit i,Or.inr (even i)⟩
    rw [wide]
    have := high i
    omega
  have units : ∀ r ∈ P, IsUnit (((r:ZMod (p^3))^3)⁻¹) := by
    intro r hr
    have u : IsUnit (r:ZMod (p^3)) :=
      (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 3)).mpr (valid r hr).2.2.1
    obtain ⟨v,hv⟩ := u.pow 3
    rw [← hv,ZMod.inv_coe_unit]
    exact Units.isUnit _
  have size : p^3 ≤ #P + 1 := by
    rw [show #P = _ from card_image_of_injective _ strict.injective,card_range]
    omega
  intro z
  obtain ⟨T,sub,hit⟩ := Gap287.Word.unit_coverage P
    (fun r => ((r:ZMod (p^3))^3)⁻¹) units size z
  exact ⟨T,fun r hr => valid _ (sub hr),hit⟩

theorem prime_cases (hp : p.Prime) : p = 2 ∨ p = 3 ∨ 5 ≤ p := by
  have lo := hp.two_le
  have ne : p ≠ 4 := by intro eq;subst p;exact (by decide : ¬ Nat.Prime 4) hp
  omega

theorem enough (hp : p.Prime) (s : ℕ) : Reach p s := by
  rcases prime_cases hp with rfl | rfl | big
  · exact pair s
  · exact triple s
  · exact large hp big s

theorem span_bound (hp : p.Prime) : 10*span p < 3*p^5 := by
  rcases prime_cases hp with rfl | rfl | big
  · decide
  · decide
  · have width : span p = 4*p^3 := by simp [span,show p ≠ 2 by omega,show p ≠ 3 by omega]
    have le : 10*4 < 3*p^2 := by nlinarith
    rw [width,show 5 = 2+3 by decide,pow_add,← Nat.mul_assoc,← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right le (pow_pos hp.pos _)

end Gap287.G23.EvenPower
end
