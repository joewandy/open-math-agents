import FivePair

/-! The geometric implication for one level. No arithmetic independence
of the omissions or the different multiplier choices is required. -/

noncomputable section
namespace Gap287.G23.Five
open Finset FiveCenters
open scoped Classical

namespace Level

def Packed (g : Level) (Q : ℕ → ℕ → Prop) (Z : ℕ → Prop) (bound : ℝ) :=
  ∃ W : Finset Couple, bound < #W ∧ (∀ w ∈ W, g.Pair Q Z w) ∧
    (W:Set Couple).PairwiseDisjoint Couple.bases ∧ (W:Set Couple).PairwiseDisjoint Couple.ends

variable {g : Level} {l : ℕ} {C : Finset Cell} {η : ℝ}
    {Q : ℕ → ℕ → Prop} {Z : ℕ → Prop}

theorem pack (data : g.Compatible Q Z) {T : Finset ℕ} (many : η < #T)
    (lost : ∀ t ∈ T, g.Window t ∧ g.Lost Z t) :
    g.Packed Q Z (η-3) := by
  obtain ⟨U,sub,big,safe⟩ := retain Q many lost
  choose! w param pairs using fun t (ht : t ∈ U) =>
    make_pair data (lost t (sub ht)).1 (lost t (sub ht)).2 (safe t ht)
  have inj : Set.InjOn w ↑U := by
    intro i hi j hj eq
    exact (param i hi).symm.trans ((congrArg Couple.t eq).trans (param j hj))
  let W := U.image w
  have valid : ∀ a ∈ W, g.Pair Q Z a := by
    intro a ha
    obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
    exact pairs t ht
  have recover : Set.InjOn Couple.t ↑W := by
    intro a ha b hb eq
    obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hb
    exact congrArg w ((param t ht).symm.trans (eq.trans (param s hs)))
  refine ⟨W,?_,valid,?_,?_⟩
  · unfold W
    rw [card_image_of_injOn inj]
    exact big
  · intro a ha b hb ne
    exact (valid a ha).bases (valid b hb) (fun eq => ne (recover ha hb eq))
  · intro a ha b hb ne
    exact (valid a ha).ends (valid b hb) (fun eq => ne (recover ha hb eq))

/-- Main theorem. Take η = d₀ L / ℓ. -/
theorem failure (cells : ∀ j ∈ C, g.Valid j) (δ : g.Dilation l)
    (supply : g.Supply C l η) (data : g.Compatible Q Z) (fail : ¬ g.Covers Q Z) :
    g.Packed Q Z (η-3) := by
  obtain ⟨_,many,lost⟩ := lost_parameters cells δ supply fail
  exact pack data many lost

theorem Packed.exists_pair (h : g.Packed Q Z η) (nn : 0 ≤ η) :
    ∃ n, g.H Q n ∧ g.H Q (n+1) ∧ (¬ Z n ∨ ¬ Z (n+1)) := by
  obtain ⟨_,size,pairs,_,_⟩ := h
  obtain ⟨w,hw⟩ := card_pos.mp (Nat.cast_pos.mp (nn.trans_lt size))
  have p := pairs w hw
  exact ⟨w.n,p.both.1,p.both.2,p.selected⟩

/-- When there are no adjacent short sites, all short sites may be omitted. -/
theorem all_short (cells : ∀ j ∈ C, g.Valid j) (δ : g.Dilation l)
    (supply : g.Supply C l η) (enough : 3 ≤ η)
    (safe : ∀ n, g.H Q n → ¬ g.H Q (n+1)) :
    g.Covers Q (g.H Q) := by
  have data : g.Compatible Q (g.H Q) :=
    ⟨fun _ h => h,fun n a _ => Or.inr (safe n a)⟩
  by_contra fail
  obtain ⟨n,hn,hn',_⟩ :=
    (failure cells δ supply data fail).exists_pair (sub_nonneg.mpr enough)
  exact safe n hn hn'

end Level

end Gap287.G23.Five
end
