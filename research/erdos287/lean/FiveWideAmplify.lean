import FiveWideLost
import FiveConstant

/-! Count unscaled witnesses l r h c. Apply the common factor of four
to their union only after counting all incidences. -/

noncomputable section
namespace Gap287.G23.Five
open Finset FiveCenters
open scoped Classical

namespace Level

variable {g : Level} {C : Finset Cell} {P D : Finset ℕ} {η : ℝ} {t : ℕ}
    {Q : ℕ → ℕ → Prop} {Z : ℕ → Prop}

/-- Positivity of the represented value alone suffices to cancel
the chosen row, label and last multiplier. -/
theorem Support.positive_count (s : g.Support C P) (tp : 0 < t)
    (sub : D ⊆ g.usable P) (allD : ∀ l ∈ D, g.Made C l t) :
    (#D:ℝ) ≤ 3*10^12*g.u := by
  rcases D.eq_empty_or_nonempty with empty|⟨l,hl⟩
  · rw [empty,card_empty,Nat.cast_zero]; linarith [g.up]
  have few := s.limit (sub hl) (allD l hl)
  choose! z mem _inside _pos eq using fun l (hl : l ∈ D) => s.options (allD l hl)
  have inj : Set.InjOn z ↑D := by
    intro a ha b hb same
    have factor := Nat.pos_of_mul_pos_left (tp.trans_eq (eq b hb))
    have e := (eq a ha).symm.trans (eq b hb)
    rw [same] at e
    exact Nat.eq_of_mul_eq_mul_right factor e
  exact (Nat.cast_le.mpr (card_le_card_of_injOn z mem inj)).trans (option_bound few g)

theorem wide_amplified (support : g.Support C P) (cells : ∀ j ∈ C, g.WideValid j)
    (room : g.M*g.x ≤ 90*g.L) (outer : g.Supply C 1 η) (nn : 0 ≤ η)
    (data : g.Compatible Q Z) (fail : ¬ g.Covers Q Z) :
    g.Packed Q Z (g.raw η - 3) := by
  let A := g.usable P
  have many : 0.01*g.X < #A := support.count
  have live : A.Nonempty :=
    card_pos.mp (Nat.cast_pos.mp ((mul_pos (by norm_num) g.X_pos).trans many))
  have allδ : ∀ l ∈ A, g.Dilation l := fun l hl => g.eligible l (mem_filter.mp hl).1
  choose! T card good using fun l (hl : l ∈ A) =>
    wide_lost cells (allδ l hl) room outer fail
  let U := A.biUnion T
  have marks (t : ℕ) (ht : t ∈ U) : g.Window (4*t) ∧ g.Lost Z (4*t) := by
    obtain ⟨l,hl,mem⟩ := mem_biUnion.mp ht
    have h := good l hl t mem
    exact ⟨h.1,h.2.1⟩
  have above (t : ℕ) (ht : t ∈ U) :
      (#(A.filter (fun l => t ∈ T l)):ℝ) ≤ 3*10^12*g.u := by
    have tp : 0 < t := by
      by_contra! bad
      have h := (marks t ht).1.bounds.1
      simp [Nat.eq_zero_of_le_zero bad] at h
    refine support.positive_count tp (filter_subset _ _) ?_
    intro l hl
    obtain ⟨a,b⟩ := mem_filter.mp hl
    exact (good l a t b).2.2
  apply pack data (T := U.image (fun t => 4*t))
  · rw [card_image_of_injective U (show Function.Injective (fun t : ℕ => 4*t)
      from fun _ _ h => Nat.eq_of_mul_eq_mul_left (by decide) h)]
    apply (div_lt_iff₀ (mul_pos (by norm_num : (0:ℝ) < 3*10^12) g.up)).mpr
    calc
      _ ≤ (#A:ℝ)*η := mul_le_mul_of_nonneg_right many.le nn
      _ = ∑ _l ∈ A, η := by rw [sum_const,nsmul_eq_mul]
      _ < ∑ l ∈ A, (#(T l):ℝ) := sum_lt_sum_of_nonempty live card
      _ = ∑ t ∈ U, (#(A.filter (fun l => t ∈ T l)):ℝ) := incidence A T
      _ ≤ ∑ _t ∈ U, 3*10^12*g.u := sum_le_sum above
      _ = (#U:ℝ)*(3*10^12*g.u) := by rw [sum_const,nsmul_eq_mul]
  · intro s hs
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
    exact marks t ht

theorem wide_failure (s : Scale g.L g.u) (w : g.x = width g.L g.u)
    (support : g.Support C P) (cells : ∀ j ∈ C, g.WideValid j)
    (outer : g.Supply C 1 (tolerance g.L g.u))
    (data : g.Compatible Q Z) (fail : ¬ g.Covers Q Z) :
    g.Packed Q Z g.target := by
  have nn := (mul_nonneg (by norm_num) g.up.le).trans s.tolerance_big
  obtain ⟨W,many,rest⟩ := wide_amplified support cells (wide_room s w) outer nn data fail
  exact ⟨W,(compare s w).trans_lt many,rest⟩

end Level

end Gap287.G23.Five
end
