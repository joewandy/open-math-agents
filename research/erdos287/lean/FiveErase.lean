import FiveLost

/-! Each exceptional base costs at most one parameter. -/

noncomputable section
namespace Gap287.G23.Five
open Finset FiveCenters
open scoped Classical

namespace Level

def exceptional : Finset ℕ := {3,5,11}

def Bad (g : Level) (Q : ℕ → ℕ → Prop) (Z : ℕ → Prop) (t : ℕ) :=
  ∃ q ∈ exceptional, ∃ i, Index i ∧ ∃ e, g.Hit Q Z t i q e

variable {g : Level} {Q : ℕ → ℕ → Prop} {Z : ℕ → Prop} {t i q e : ℕ} {T : Finset ℕ}

theorem erased (window : ∀ t ∈ T, g.Window t) (Q : ℕ → ℕ → Prop) (Z : ℕ → Prop) :
    #(T.filter (g.Bad Q Z)) ≤ 3 := by
  let E := T.filter (g.Bad Q Z)
  have bad (t : ℕ) (ht : t ∈ E) : ∃ q ∈ exceptional, ∃ i, Index i ∧ ∃ e, g.Hit Q Z t i q e :=
    (mem_filter.mp ht).2
  choose! q inside i hi e hit using bad
  have inj : Set.InjOn q ↑E := by
    intro a ha b hb eq
    have fromB := hit b hb
    rw [← eq] at fromB
    exact ((hit a ha).unique fromB (window a (mem_filter.mp ha).1)
      (window b (mem_filter.mp hb).1) (hi a ha) (hi b hb)).1
  have f : E.image q ⊆ exceptional := by
    intro r hr
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hr
    exact inside a ha
  calc
    #E = #(E.image q) := (card_image_of_injOn inj).symm
    _ ≤ #exceptional := card_le_card f
    _ = 3 := by decide

theorem Hit.unit (h : g.Hit Q Z t i q e) (hi : Index i) (safe : ¬ g.Bad Q Z t) :
    (q^(e+1)).Coprime 165 := by
  have prime := h.1.1
  have away : q ∉ exceptional := fun m => safe ⟨q,m,i,hi,e,h⟩
  apply Nat.Coprime.pow_left
  apply prime.coprime_iff_not_dvd.mpr
  intro bad
  apply away
  simp only [exceptional,mem_insert,mem_singleton]
  rcases prime.dvd_mul.mp (show q ∣ 3*(5*11) from bad) with a|b
  · exact Or.inl (((Nat.dvd_prime (by decide : Nat.Prime 3)).mp a).resolve_left prime.ne_one)
  rcases prime.dvd_mul.mp b with c|d
  · exact Or.inr (Or.inl (((Nat.dvd_prime (by decide : Nat.Prime 5)).mp c).resolve_left prime.ne_one))
  · exact Or.inr (Or.inr (((Nat.dvd_prime (by decide : Nat.Prime 11)).mp d).resolve_left prime.ne_one))

theorem Lost.hit (lost : g.Lost Z t) (data : g.Compatible Q Z) (hi : Index i) :
    ∃ q e, g.Hit Q Z t i q e := by
  rcases lost i hi with left|right
  · obtain ⟨_,_,q,e,h,dv⟩ := data.omitted _ left
    exact ⟨q,e,h,false,left,dv⟩
  · obtain ⟨_,_,q,e,h,dv⟩ := data.omitted _ right
    exact ⟨q,e,h,true,right,dv⟩

theorem retain {η : ℝ} (Q : ℕ → ℕ → Prop) (many : η < #T)
    (allT : ∀ t ∈ T, g.Window t ∧ g.Lost Z t) :
    ∃ U ⊆ T, η - 3 < #U ∧ ∀ t ∈ U, ¬ g.Bad Q Z t := by
  let D := T.filter (g.Bad Q Z)
  have small : #D ≤ 3 := erased (T := T) (fun t ht => (allT t ht).1) Q Z
  refine ⟨T \ D,sdiff_subset,?_,?_⟩
  · have le : #T ≤ #(T \ D) + 3 := by
      rw [card_sdiff_of_subset (show D ⊆ T from filter_subset _ _)]
      omega
    have h : (#T:ℝ) ≤ #(T \ D) + 3 := by exact_mod_cast le
    linarith only [many,h]
  · intro t ht bad
    obtain ⟨a,b⟩ := mem_sdiff.mp ht
    exact b (mem_filter.mpr ⟨a,bad⟩)

end Level

end Gap287.G23.Five
end
