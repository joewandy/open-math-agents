import FiveFiber
import FiveResult

/-! A single outer supply suffices for all allowed dilations.
Count incidences before discarding the three exceptional parameters. -/

noncomputable section
namespace Gap287.G23.Five
open Finset FiveCenters
open scoped Classical

namespace Level
variable {g : Level} {C : Finset Cell} {η : ℝ} {l : ℕ}
    {Q : ℕ → ℕ → Prop} {Z : ℕ → Prop} {P : Finset ℕ}

theorem factor (l : ℕ) (m : Cell → ℕ) (j : Cell) :
    sites l m j = l*sites 1 m j := by simp only [sites,base,one_mul,Nat.mul_assoc]

theorem Supply.dilate (outer : g.Supply C 1 η) (δ : g.Dilation l) :
    g.Supply C l η := by
  let : Fact (Nat.Prime g.p) := ⟨g.prime⟩
  have cop := δ.cop.of_dvd_right (Nat.dvd_mul_left g.p 165)
  have nonzero : (l : ZMod g.p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact g.prime.coprime_iff_not_dvd.mp cop.symm
  intro m sm unit D sub cost z
  have nd : ∀ j ∈ C, ¬ g.p ∣ sites 1 m j := by
    intro j hj dv
    apply unit j hj
    rw [factor]
    exact dvd_mul_of_dvd_right dv _
  obtain ⟨S,inside,total⟩ := outer m sm nd D sub cost (l*z)
  refine ⟨S.image (fun k => l*k),?_,?_⟩
  · intro a ha
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (inside hk)
    exact mem_image.mpr ⟨j,hj,factor l m j⟩
  · have inj : Set.InjOn (fun k => l*k) ↑S :=
      fun _ _ _ _ eq => Nat.eq_of_mul_eq_mul_left δ.pos eq
    rw [sum_image inj]
    simp only [Nat.cast_mul,mul_inv]
    rw [← mul_sum,total,inv_mul_cancel_left₀ nonzero]

/-- Counting the incidences (l,t) over a finite family of sets in either order. -/
theorem incidence (A : Finset ℕ) (T : ℕ → Finset ℕ) :
    (∑ l ∈ A, (#(T l):ℝ)) =
      ∑ t ∈ A.biUnion T, (#(A.filter (fun l => t ∈ T l)):ℝ) := by
  rw [← transpose A (A.biUnion T) (fun l t => t ∈ T l)]
  apply sum_congr rfl
  intro l hl
  have eq : (A.biUnion T).filter (fun t => t ∈ T l) = T l := by
    ext t
    exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨mem_biUnion.mpr ⟨l,hl,h⟩,h⟩⟩
  rw [eq]

def raw (g : Level) (η : ℝ) := 0.01*g.X*η/(3*10^12*g.u)

theorem Support.many (support : g.Support C P) (cells : ∀ j ∈ C, g.Valid j)
    (outer : g.Supply C 1 η) (nn : 0 ≤ η) (fail : ¬ g.Covers Q Z) :
    ∃ U : Finset ℕ, g.raw η < #U ∧ ∀ t ∈ U, g.Window t ∧ g.Lost Z t := by
  let A := g.usable P
  have many : 0.01*g.X < #A := support.count
  have live : A.Nonempty :=
    card_pos.mp (Nat.cast_pos.mp ((mul_pos (by norm_num) g.X_pos).trans many))
  have allδ : ∀ l ∈ A, g.Dilation l := fun l hl => g.eligible l (mem_filter.mp hl).1
  choose! T card good using fun l (hl : l ∈ A) =>
    lost_detail cells (allδ l hl) (outer.dilate (allδ l hl)) fail
  let U := A.biUnion T
  have above (t : ℕ) :
      (#(A.filter (fun l => t ∈ T l)):ℝ) ≤ 3*10^12*g.u := by
    refine support.multiplicity (t := t) cells (filter_subset _ _) ?_
    intro l hl
    obtain ⟨a,b⟩ := mem_filter.mp hl
    exact (good l a t b).2.2
  refine ⟨U,?_,?_⟩
  · apply (div_lt_iff₀ (mul_pos (by norm_num : (0:ℝ) < 3*10^12) g.up)).mpr
    calc
      _ ≤ (#A:ℝ)*η := mul_le_mul_of_nonneg_right many.le nn
      _ = ∑ _l ∈ A, η := by rw [sum_const,nsmul_eq_mul]
      _ < ∑ l ∈ A, (#(T l):ℝ) := sum_lt_sum_of_nonempty live card
      _ = ∑ t ∈ U, (#(A.filter (fun l => t ∈ T l)):ℝ) := incidence A T
      _ ≤ ∑ _t ∈ U, 3*10^12*g.u := sum_le_sum fun t _ => above t
      _ = (#U:ℝ)*(3*10^12*g.u) := by rw [sum_const,nsmul_eq_mul]
  · intro t ht
    obtain ⟨l,hl,mem⟩ := mem_biUnion.mp ht
    have h := good l hl t mem
    exact ⟨h.1,h.2.1⟩

theorem amplified (support : g.Support C P) (cells : ∀ j ∈ C, g.Valid j)
    (outer : g.Supply C 1 η) (nn : 0 ≤ η)
    (data : g.Compatible Q Z) (fail : ¬ g.Covers Q Z) :
    g.Packed Q Z (g.raw η - 3) := by
  obtain ⟨_,size,h⟩ := support.many cells outer nn fail
  exact pack data size h

theorem unblocked (cells : ∀ j ∈ C, g.Valid j) (outer : g.Supply C 1 η)
    (enough : 3 ≤ η) (safe : ∀ n, g.H Q n → ¬ g.H Q (n+1)) :
    g.Covers Q (g.H Q) := by
  obtain ⟨_,δ⟩ := g.exists_dilation
  exact all_short cells δ (outer.dilate δ) enough safe

end Level

end Gap287.G23.Five
end
