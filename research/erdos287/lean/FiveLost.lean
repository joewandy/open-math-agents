import FiveWindow

/-! Independently choose a usable center at every surviving cell.
At an erased cell a legal default multiplier is still supplied. -/

noncomputable section
namespace Gap287.G23.Five
open Finset FiveCenters
open scoped Classical

namespace Level

def Lost (g : Level) (Z : ℕ → Prop) (t : ℕ) :=
  ∀ i, Index i → Z (g.d*(i*t)-1) ∨ Z (g.d*(i*t)+1)

variable {g : Level} {l t c : ℕ} {j : Cell} {C : Finset Cell} {η : ℝ}
    {Q : ℕ → ℕ → Prop} {Z : ℕ → Prop}

theorem pick_center (g : Level) (Z : ℕ → Prop) (t : ℕ) :
    ∃ i, Index i ∧ (¬ g.Lost Z t → ¬ Z (g.d*(i*t)-1) ∧ ¬ Z (g.d*(i*t)+1)) := by
  by_cases lost : g.Lost Z t
  · exact ⟨2,by decide,fun h => False.elim (h lost)⟩
  unfold Lost at lost
  push Not at lost
  obtain ⟨i,hi,clear⟩ := lost
  exact ⟨i,hi,fun _ => clear⟩

theorem small_index (cp : 0 < c) (ub : (c:ℝ) < 2000000*g.u) {i : ℕ} (hi : Index i) :
    g.Small (i*c) := by
  have ip : 0 < i := by have := hi.1; omega
  refine ⟨Nat.mul_pos ip cp,?_⟩
  have bound : (i:ℝ)*c ≤ 6*(c:ℝ) := by exact_mod_cast Nat.mul_le_mul_right c hi.2
  rw [Nat.cast_mul]
  unfold M
  linarith only [ub,bound]

/-- The chosen value is an allowed index. In particular it avoids every short level. -/
theorem choose_index (Q : ℕ → ℕ → Prop) (Z : ℕ → Prop)
    (v : g.Valid j) (δ : g.Dilation l) (cp : 0 < c) (ub : (c:ℝ) < 2000000*g.u)
    (w : g.Window (base l j*c)) :
    ∃ m, g.Small m ∧ ¬ g.p ∣ base l j*m ∧
      (¬ g.Lost Z (base l j*c) → g.Clear Q Z (base l j*m)) := by
  obtain ⟨i,hi,clear⟩ := g.pick_center Z (base l j*c)
  have ok := small_index cp ub hi
  have unit := v.field δ ok
  refine ⟨i*c,ok,unit,fun live => ?_⟩
  rw [Nat.mul_left_comm (base l j) i c] at unit ⊢
  obtain ⟨a,b⟩ := w.center hi
  have pos := Nat.pos_of_mul_pos_left ((Nat.zero_le _).trans_lt a)
  have even : 2 ∣ base l j*c := dvd_trans (by decide : 2 ∣ 14) w.div
  exact ⟨pos,dvd_mul_of_dvd_right even i,unit,a,b,off_short Q pos unit,clear live⟩

theorem use_supply {m : Cell → ℕ} {D : Finset Cell}
    (cells : ∀ j ∈ C, g.Valid j) (δ : g.Dilation l) (supply : g.Supply C l η)
    (sm : ∀ j ∈ C, g.Small (m j)) (sub : D ⊆ C) (few : (#D:ℝ) ≤ η)
    (clear : ∀ j ∈ C \ D, g.Clear Q Z (sites l m j)) :
    g.Covers Q Z := by
  intro z
  have unit : ∀ j ∈ C, ¬ g.p ∣ sites l m j :=
    fun j hj => (cells j hj).field δ (sm j hj)
  obtain ⟨S,subS,sum⟩ := supply m sm unit D sub few z
  refine ⟨S,fun k hk => ?_,sum⟩
  obtain ⟨j,hj,rfl⟩ := mem_image.mp (subS hk)
  exact clear j hj

def Made (g : Level) (C : Finset Cell) (l t : ℕ) :=
  ∃ j ∈ C, ∃ c : ℕ, 0 < c ∧ (c:ℝ) < 2000000*g.u ∧ t = base l j*c

/-- The bound counts distinct parameters t, even when c varies arbitrarily. -/
theorem lost_detail (cells : ∀ j ∈ C, g.Valid j) (δ : g.Dilation l)
    (supply : g.Supply C l η) (fail : ¬ g.Covers Q Z) :
    ∃ T : Finset ℕ, η < #T ∧ ∀ t ∈ T, g.Window t ∧ g.Lost Z t ∧ g.Made C l t := by
  choose! c pos cap _div window using fun j (hj : j ∈ C) => (cells j hj).place δ
  choose! m sm _unit clear using fun j (hj : j ∈ C) =>
    choose_index Q Z (cells j hj) δ (pos j hj) (cap j hj) (window j hj)
  let D := C.filter (fun j => g.Lost Z (sites l c j))
  have sub : D ⊆ C := filter_subset _ _
  have many : η < #D := by
    by_contra! few
    apply fail
    apply use_supply cells δ supply sm sub few
    intro j hj
    obtain ⟨inC,live⟩ := mem_sdiff.mp hj
    exact clear j inC (fun lost => live (mem_filter.mpr ⟨inC,lost⟩))
  have small : ∀ j ∈ C, g.Small (c j) := by
    intro j hj
    refine ⟨pos j hj,?_⟩
    unfold M
    linarith only [cap j hj,g.up]
  have recover := injective cells δ small
  refine ⟨D.image (sites l c),?_,?_⟩
  · rw [card_image_of_injOn (recover.mono sub)]
    exact many
  · intro t ht
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    exact ⟨window j (sub hj),(mem_filter.mp hj).2,j,sub hj,c j,pos j (sub hj),cap j (sub hj),rfl⟩

theorem lost_parameters (cells : ∀ j ∈ C, g.Valid j) (δ : g.Dilation l)
    (supply : g.Supply C l η) (fail : ¬ g.Covers Q Z) :
    ∃ T : Finset ℕ, η < #T ∧ ∀ t ∈ T, g.Window t ∧ g.Lost Z t := by
  obtain ⟨T,many,allT⟩ := lost_detail cells δ supply fail
  exact ⟨T,many,fun t ht => ⟨(allT t ht).1,(allT t ht).2.1⟩⟩

end Level

end Gap287.G23.Five
end
