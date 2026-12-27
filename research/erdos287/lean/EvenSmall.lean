import EvenTiny

/-! Transfer the two small certificates to every translated root interval. -/

noncomputable section
namespace Gap287.G23.EvenPower
open Finset
open scoped Classical

def span (p : ℕ) : ℕ := if p = 2 then 8 else if p = 3 then 54 else 4*p^3

def Root (p s r : ℕ) :=
  s < r ∧ r ≤ s + span p ∧ ¬ p ∣ r ∧ (p = 2 ∨ 2 ∣ r)

def Reach (p s : ℕ) :=
  ∀ z : ZMod (p^3), ∃ R : Finset ℕ, (∀ r ∈ R, Root p s r) ∧
    (∑ r ∈ R, ((r:ZMod (p^3))^3)⁻¹) = z

variable {p : ℕ}

theorem shift (s : ℕ) (pos : 0 < span p) (full : p^3 ∣ span p) (even : 2 ∣ span p)
    (z : ZMod (p^3)) (T : Finset ℕ)
    (good : ∀ j ∈ T, j < span p ∧ ¬p ∣ j ∧ (p = 2 ∨ 2 ∣ j))
    (eq : (∑ j ∈ T, ((j:ZMod (p^3))^3)⁻¹) = z) :
    ∃ R : Finset ℕ, (∀ r ∈ R, Root p s r) ∧
      (∑ r ∈ R, ((r:ZMod (p^3))^3)⁻¹) = z := by
  let m := span p
  let : NeZero m := ⟨pos.ne'⟩
  let f := fun j : ℕ => s+1 + ((j:ZMod m)-↑(s+1:ℕ)).val
  have mod (j : ℕ) : f j ≡ j [MOD m] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    unfold f
    rw [Nat.cast_add,ZMod.natCast_zmod_val,add_sub_cancel]
  have inj : Set.InjOn f ↑T := by
    intro i hi j hj eq
    have h := mod i
    rw [eq] at h
    exact (h.symm.trans (mod j)).eq_of_lt_of_lt (good i hi).1 (good j hj).1
  refine ⟨T.image f,?_,?_⟩
  · intro r hr
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hr
    obtain ⟨_,unit,par⟩ := good j hj
    have dv : p ∣ m := (dvd_pow_self p (by decide : 3 ≠ 0)).trans full
    have fit : f j ≤ s + m := by
      unfold f
      have lt := ZMod.val_lt ((j:ZMod m)-((s+1:ℕ):ZMod m))
      omega
    exact ⟨by unfold f;omega,fit,fun bad => unit (((mod j).dvd_iff dv).mp bad),
      par.imp_right ((mod j).dvd_iff even).mpr⟩
  · rw [sum_image inj,← eq]
    apply sum_congr rfl
    intro i _
    rw [(ZMod.natCast_eq_natCast_iff ..).mpr ((mod i).of_dvd full)]

theorem pair (s : ℕ) : Reach 2 s := by
  intro z
  obtain ⟨good,hit⟩ := eight ⟨z.val,z.val_lt⟩
  refine shift s (by decide) (by decide) (by decide) z (code2 z.val)
    (fun i hi => ⟨(good _ hi).1,(good _ hi).2,Or.inl rfl⟩) ?_
  exact hit.trans (ZMod.natCast_zmod_val z)

theorem triple (s : ℕ) : Reach 3 s := by
  intro z
  obtain ⟨good,hit⟩ := twenty_seven ⟨z.val,z.val_lt⟩
  refine shift s (by decide) (by decide) (by decide) z (code3 z.val)
    (fun i hi => ⟨(good _ hi).1,(good _ hi).2.1,Or.inr (good _ hi).2.2⟩) ?_
  exact hit.trans (ZMod.natCast_zmod_val z)

end Gap287.G23.EvenPower
end
