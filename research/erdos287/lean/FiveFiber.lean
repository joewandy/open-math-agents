import FiveSupport
import FiveLost

/-! At most 103 primes of the support can appear in a parameter t.
A row, column and small multiplier then determine the dilation. -/

noncomputable section
namespace Gap287.G23.Five
open Finset FiveCenters
open scoped Classical

namespace Level

variable {g : Level} {C : Finset Cell} {P D : Finset ℕ} {l t q : ℕ}

theorem Support.product (s : g.Support C P) (a b : ℕ) :
    #(factors P (a*b)) ≤ #(factors P a) + #(factors P b) := by
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro q hq
  obtain ⟨mem,dv⟩ := mem_filter.mp hq
  rcases (s.prime _ mem).dvd_mul.mp dv with left|right
  · exact mem_union_left _ (mem_filter.mpr ⟨mem,left⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨mem,right⟩)

theorem Support.single (s : g.Support C P) (hq : q ∈ P) :
    #(factors P q) ≤ 1 := by
  have sub : factors P q ⊆ {q} := by
    intro r hr
    obtain ⟨mem,dv⟩ := mem_filter.mp hr
    exact mem_singleton.mpr (((Nat.dvd_prime (s.prime q hq)).mp dv).resolve_left (s.prime _ mem).ne_one)
  exact (card_le_card sub).trans_eq (card_singleton _)

theorem Support.two (s : g.Support C P) (hq : q ∈ columns P) :
    #(factors P q) ≤ 2 := by
  rcases mem_union.mp hq with one|two
  · exact (s.single one).trans (by decide)
  obtain ⟨⟨a,b⟩,pair,rfl⟩ := mem_image.mp two
  obtain ⟨x,y⟩ := mem_product.mp pair
  exact (s.product a b).trans (Nat.add_le_add (s.single x) (s.single y))

theorem Support.limit (s : g.Support C P) (hl : l ∈ g.usable P) (h : g.Made C l t) :
    #(factors P t) ≤ 103 := by
  obtain ⟨j,hj,c,cp,cm,rfl⟩ := h
  have small : factors P c = ∅ := by
    apply eq_empty_of_forall_notMem
    intro q bad
    obtain ⟨hq,dv⟩ := mem_filter.mp bad
    have bounds := (Nat.cast_le (α := ℝ) |>.mpr (Nat.le_of_dvd cp dv)).trans_lt cm
    have high := s.high _ hq
    unfold M at high
    linarith only [bounds,high,g.up]
  have first : #(factors P l) ≤ 100 := (mem_filter.mp hl).2
  obtain ⟨x,y⟩ := s.shape j hj
  have row := s.single x
  have col := s.two y
  have a := s.product l j.1
  have b := s.product (l*j.1) j.2
  have d := s.product (l*j.1*j.2) c
  rw [small,card_empty] at d
  unfold base
  omega

theorem column_down {h : ℕ} (hh : h ∈ columns P) (dv : h ∣ t) :
    h ∈ columns (factors P t) := by
  rcases mem_union.mp hh with one|two
  · exact mem_union_left _ (mem_filter.mpr ⟨one,dv⟩)
  obtain ⟨⟨a,b⟩,mem,rfl⟩ := mem_image.mp two
  obtain ⟨ha,hb⟩ := mem_product.mp mem
  refine mem_union_right _ (mem_image.mpr ⟨(a,b),mem_product.mpr ⟨?_,?_⟩,rfl⟩)
  · exact mem_filter.mpr ⟨ha,(Nat.dvd_mul_right a b).trans dv⟩
  · exact mem_filter.mpr ⟨hb,(Nat.dvd_mul_left b a).trans dv⟩

theorem column_count (B : Finset ℕ) : #(columns B) ≤ #B + #B*#B := by
  refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
  exact card_image_le.trans_eq (card_product B B)

/-- Possible row, column and last multiplier, without the dilation. -/
def options (g : Level) (B : Finset ℕ) :=
  (B ×ˢ columns B) ×ˢ Icc 1 ⌊2000000*g.u⌋₊

theorem option_bound {B : Finset ℕ} (few : #B ≤ 103) (g : Level) :
    (#(g.options B):ℝ) ≤ 3*10^12*g.u := by
  have labels : #B * #(columns B) ≤ 103*(103+103*103) :=
    Nat.mul_le_mul few ((column_count B).trans (Nat.add_le_add few (Nat.mul_le_mul few few)))
  have pos : 0 ≤ 2000000*g.u := by linarith [g.up]
  rw [options,card_product,card_product,Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_mul]
  have bound : (↑(#B * #(columns B)):ℝ) ≤ 103*(103+103*103) := by exact_mod_cast labels
  refine (mul_le_mul bound (Nat.floor_le pos) (Nat.cast_nonneg _) (by norm_num)).trans ?_
  linarith only [g.up]

theorem Support.options (s : g.Support C P) (h : g.Made C l t) :
    ∃ z ∈ g.options (factors P t), z.1 ∈ C ∧ 0 < z.2 ∧ t = l*(z.1.1*z.1.2*z.2) := by
  obtain ⟨j,hj,c,cp,cm,rfl⟩ := h
  have dv : j.1 ∣ base l j*c :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_mul_left j.1 l) j.2) c
  have dh : j.2 ∣ base l j*c :=
    dvd_mul_of_dvd_left (Nat.dvd_mul_left j.2 (l*j.1)) c
  obtain ⟨a,b⟩ := s.shape _ hj
  have r : j.1 ∈ factors P (base l j*c) := mem_filter.mpr ⟨a,dv⟩
  exact ⟨(j,c),mem_product.mpr ⟨mem_product.mpr ⟨r,column_down b dh⟩,
    mem_Icc.mpr ⟨cp,Nat.le_floor cm.le⟩⟩,hj,cp,by simp only [base,Nat.mul_assoc]⟩

/-- One witness bounds the support, then each dilation uses a different option. -/
theorem Support.multiplicity (s : g.Support C P) (cells : ∀ j ∈ C, g.Valid j)
    (sub : D ⊆ g.usable P) (allD : ∀ l ∈ D, g.Made C l t) :
    (#D:ℝ) ≤ 3*10^12*g.u := by
  rcases D.eq_empty_or_nonempty with empty|⟨l,hl⟩
  · rw [empty,card_empty,Nat.cast_zero]; linarith [g.up]
  have few := s.limit (sub hl) (allD l hl)
  choose! z mem inside pos eq using fun l (hl : l ∈ D) => s.options (allD l hl)
  have inj : Set.InjOn z ↑D := by
    intro a ha b hb same
    have H := cells _ (inside b hb)
    have factor := Nat.mul_pos (Nat.mul_pos H.prime.pos H.pos) (pos b hb)
    have e := (eq a ha).symm.trans (eq b hb)
    rw [same] at e
    exact Nat.eq_of_mul_eq_mul_right factor e
  have relation := card_le_card_of_injOn z mem inj
  exact (Nat.cast_le.mpr relation).trans (option_bound few g)

end Level

end Gap287.G23.Five
end
