import FlexMarks

/-!
The cells use the same labels as the inner Fourier theorem. These lemmas
supply the row and column conditions for a five-center argument and a
bound on the rational sums before the outer division by row primes.
-/

noncomputable section
namespace Gap287.G23.Flex

open Finset Real Rect OddSupport
open scoped Classical

variable {n x p : ℕ} {a b u Z L : ℝ} (g : Frame n x a b u Z)

theorem Profile.outer_room (s : Profile n x a b u Z) (wide : limit u*x ≤ 200*L) :
    a ≤ 200*L := by
  have big : 1 ≤ limit u := by unfold limit; linarith only [s.base]
  linarith only [le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) x) big,wide,s.xlarge,s.basic.ap]

theorem Frame.valid (wide : limit u*x ≤ 200*L) {j : ℕ × ℕ}
    (inside : j ∈ (outer L).erase p ×ˢ g.sites) :
    j.1.Prime ∧ 200*L < j.1 ∧ (j.1:ℝ) ≤ 218*L ∧ j.1 ≠ p ∧
    0.45*(x:ℝ) < j.2 ∧ (j.2:ℝ) ≤ x ∧
    ∀ q : ℕ, q.Prime → q ∣ j.2 → limit u < q := by
  obtain ⟨row,site⟩ := mem_product.mp inside
  obtain ⟨diff,prime⟩ := mem_erase.mp row
  have lp : 0 < L := by linarith only [g.s.outer_room wide,g.s.basic.ap]
  obtain ⟨pr,lo,hi⟩ := (mem_band (by positivity : 0 ≤ 200*L) (by positivity : 0 ≤ 218*L)).mp prime
  obtain ⟨_,hl,hh⟩ := g.site site
  exact ⟨pr,lo,hi,diff,hl,by exact_mod_cast hh,fun _ hq dv => g.rough site hq dv⟩

theorem Frame.mass {S : Finset ℕ} (sub : S ⊆ g.sites) (m : ℕ → ℕ)
    (pos : ∀ j ∈ S, 0 < m j) :
    ∑ j ∈ S, 1/((m j*j:ℕ):ℝ) < 2 := by
  have xp : 0 < (x:ℝ) := by exact_mod_cast g.s.xp
  have cnt : (#S:ℝ) ≤ 0.55*x + 1 := by
    have inc : S ⊆ Ioc ⌊0.45*(x:ℝ)⌋₊ x := by
      intro j hj
      obtain ⟨_,lo,hi⟩ := g.site (sub hj)
      exact mem_Ioc.mpr ⟨(Nat.floor_lt (by positivity)).mpr lo,hi⟩
    have hi : ⌊0.45*(x:ℝ)⌋₊ ≤ x := by
      exact_mod_cast (Nat.floor_le (by positivity : 0 ≤ 0.45*(x:ℝ))).trans (show 0.45*(x:ℝ) ≤ x by
        linarith only [xp])
    have bd := Nat.cast_le (α := ℝ) |>.mpr (card_le_card inc)
    rw [Nat.card_Ioc,Nat.cast_sub hi] at bd
    linarith only [bd,Nat.lt_floor_add_one (0.45*x:ℝ)]
  calc
    _ ≤ ∑ _j ∈ S, 1/(0.45*x:ℝ) := by
      refine sum_le_sum fun j hj => one_div_le_one_div_of_le (by positivity) ?_
      have lb : j ≤ m j*j := Nat.le_mul_of_pos_left _ (pos j hj)
      exact (g.site (sub hj)).2.1.le.trans (by exact_mod_cast lb)
    _ < 2 := by
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_lt_iff₀ (by positivity)]
      linarith only [cnt,g.s.xlarge,g.s.basic.ba,g.s.basic.large]

#print axioms Profile.outer_room
#print axioms Frame.valid
#print axioms Frame.mass
end Gap287.G23.Flex
end
