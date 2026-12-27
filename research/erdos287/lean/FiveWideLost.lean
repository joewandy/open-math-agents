import FiveWidePlace
import FiveAmplify

/-! Coverage on indices multiplied by four. Erased parameters are counted
before applying this common factor, so their multiplicity is unchanged. -/

noncomputable section
namespace Gap287.G23.Five
open Finset FiveCenters
open scoped Classical

namespace Level
variable {g : Level} {l c : ℕ} {j : Cell} {C : Finset Cell} {η : ℝ}
    {Q : ℕ → ℕ → Prop} {Z : ℕ → Prop}

theorem WideValid.pick (Q : ℕ → ℕ → Prop) (Z : ℕ → Prop)
    (v : g.WideValid j) (δ : g.Dilation l) (cp : 0 < c) (ub : (c:ℝ) < 2000000*g.u)
    (w : g.Window (4*(base l j*c))) :
    ∃ m, g.Small m ∧ (¬ g.Lost Z (4*(base l j*c)) → g.Clear Q Z (4*(base l j*m))) := by
  obtain ⟨i,hi,clear⟩ := g.pick_center Z (4*(base l j*c))
  have ok := small_index cp ub hi
  have p := g.prime.coprime_iff_not_dvd.mpr (v.field δ ok)
  have unit := g.prime.coprime_iff_not_dvd.mp (g.four_unit.mul_right p)
  refine ⟨i*c,ok,fun live => ?_⟩
  rw [Nat.mul_left_comm (base l j) i c,Nat.mul_left_comm 4 i] at unit ⊢
  obtain ⟨a,b⟩ := w.center hi
  have pos := Nat.pos_of_mul_pos_left ((Nat.zero_le _).trans_lt a)
  have even := dvd_trans (by decide : 2 ∣ 14) w.div
  exact ⟨pos,dvd_mul_of_dvd_right even i,unit,a,b,off_short Q pos unit,clear live⟩

theorem four_cover {m : Cell → ℕ} {D : Finset Cell}
    (cells : ∀ j ∈ C, g.WideValid j) (δ : g.Dilation l) (outer : g.Supply C 1 η)
    (sm : ∀ j ∈ C, g.Small (m j)) (sub : D ⊆ C) (few : (#D:ℝ) ≤ η)
    (clear : ∀ j ∈ C \ D, g.Clear Q Z (4*sites l m j)) :
    g.Covers Q Z := by
  let : Fact (Nat.Prime g.p) := ⟨g.prime⟩
  have nonzero : (↑(4:ℕ):ZMod g.p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact g.prime.coprime_iff_not_dvd.mp g.four_unit
  intro z
  have unit : ∀ j ∈ C, ¬ g.p ∣ sites l m j :=
    fun j hj => (cells j hj).field δ (sm j hj)
  obtain ⟨S,subS,total⟩ := outer.dilate δ m sm unit D sub few ((↑(4:ℕ):ZMod g.p)*z)
  refine ⟨S.image (fun k => 4*k),?_,?_⟩
  · intro a ha
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (subS hk)
    exact clear j hj
  · have inj : Set.InjOn (fun k : ℕ => 4*k) ↑S :=
      fun _ _ _ _ eq => Nat.eq_of_mul_eq_mul_left (by decide) eq
    rw [sum_image inj]
    simp only [Nat.cast_mul,mul_inv]
    rw [← mul_sum,total,inv_mul_cancel_left₀ nonzero]

theorem wide_lost (cells : ∀ j ∈ C, g.WideValid j) (δ : g.Dilation l)
    (room : g.M*g.x ≤ 90*g.L) (outer : g.Supply C 1 η) (fail : ¬ g.Covers Q Z) :
    ∃ T : Finset ℕ, η < #T ∧
      ∀ t ∈ T, g.Window (4*t) ∧ g.Lost Z (4*t) ∧ g.Made C l t := by
  choose! c pos cap _div window using fun j (hj : j ∈ C) => (cells j hj).place δ room
  choose! m sm clear using fun j (hj : j ∈ C) =>
    (cells j hj).pick Q Z δ (pos j hj) (cap j hj) (window j hj)
  let D := C.filter (fun j => g.Lost Z (4*sites l c j))
  have sub : D ⊆ C := filter_subset _ _
  have many : η < #D := by
    by_contra! few
    apply fail
    apply four_cover cells δ outer sm sub few
    intro j hj
    obtain ⟨inC,live⟩ := mem_sdiff.mp hj
    exact clear j inC (fun lost => live (mem_filter.mpr ⟨inC,lost⟩))
  have small : ∀ j ∈ C, g.Small (c j) := by
    intro j hj
    refine ⟨pos j hj,?_⟩
    unfold M
    linarith only [cap j hj,g.up]
  have inj : Set.InjOn (sites l c) ↑D :=
    fun _ hi _ hj eq => (cells _ (sub hi)).recover (cells _ (sub hj)) δ room
      (small _ (sub hi)) (small _ (sub hj)) eq
  refine ⟨D.image (sites l c),?_,?_⟩
  · rw [card_image_of_injOn inj]
    exact many
  · intro t ht
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    exact ⟨window j (sub hj),(mem_filter.mp hj).2,j,sub hj,c j,pos j (sub hj),cap j (sub hj),rfl⟩

end Level

end Gap287.G23.Five
end
