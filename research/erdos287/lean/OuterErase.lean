import OuterInner
import OuterReach

/-!
Charge each row losing too many cells to a disjoint portion of the
erasures. Keep all other rows outside the fixed exceptional set.
-/

noncomputable section
namespace Gap287.G23.Outer

open Finset Real Rect Flex Five
open scoped Classical

def slice (D : Finset Cell) (r : ℕ) := D.filter (fun j => j.1 = r)
def cut (D : Finset Cell) (r : ℕ) := (slice D r).image Prod.snd
def heavy (L u : ℝ) (A : Finset ℕ) (D : Finset Cell) :=
  A.filter (fun r => loss L u < #(cut D r))
def kept (L u : ℝ) (A E : Finset ℕ) (D : Finset Cell) :=
  A \ (E ∪ heavy L u A D)

variable {A E : Finset ℕ} {D : Finset Cell} {L u : ℝ} {p r h : ℕ}
    {l : Family L u} (s : Five.Scale L u)

theorem mem_cut : h ∈ cut D r ↔ (r,h) ∈ D := by
  constructor
  · intro hh
    obtain ⟨⟨a,b⟩,hs,hb⟩ := mem_image.mp hh
    obtain ⟨hd,ha⟩ := mem_filter.mp hs
    change a = r at ha
    change b = h at hb
    exact ha ▸ hb ▸ hd
  · intro hh
    exact mem_image.mpr ⟨(r,h),mem_filter.mpr ⟨hh,rfl⟩,rfl⟩

theorem sum_cuts (A : Finset ℕ) (D : Finset Cell) :
    ∑ r ∈ A, #(cut D r) ≤ #D := by
  have disj : (A : Set ℕ).PairwiseDisjoint (slice D) := by
    intro i _ j _ ne
    exact disjoint_left.mpr fun e hi hj =>
      ne ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  refine le_trans (sum_le_sum (s := A) (fun r _ => show #(cut D r) ≤ #(slice D r) from
    card_image_le)) ?_
  rw [← card_biUnion disj]
  apply card_le_card
  intro e he
  obtain ⟨_,_,inside⟩ := mem_biUnion.mp he
  exact (mem_filter.mp inside).1

theorem mem_kept (hr : r ∈ kept L u A E D) :
    r ∈ A ∧ r ∉ E ∧ #(cut D r) ≤ loss L u := by
  obtain ⟨inside,out⟩ := mem_sdiff.mp hr
  exact ⟨inside,fun he => out (mem_union_left _ he),le_of_not_gt fun gt =>
    out (mem_union_right _ (mem_filter.mpr ⟨inside,gt⟩))⟩

include s

theorem few_heavy (limitD : (#D:ℝ) ≤ tolerance L u) (A : Finset ℕ) :
    (#(heavy L u A D):ℝ) ≤ L/ell L := by
  let H := heavy L u A D
  have cost : #H*loss L u ≤ #D := by
    calc
      _ = ∑ _r ∈ H, loss L u := by rw [sum_const,smul_eq_mul]
      _ ≤ ∑ r ∈ H, #(cut D r) := sum_le_sum fun _ hr => (mem_filter.mp hr).2.le
      _ ≤ _ := sum_cuts H D
  apply le_of_mul_le_mul_left _ (show 0 < (loss L u:ℝ) by linarith only [s.loss_one])
  rw [← mul_div_assoc,mul_comm (loss L u:ℝ)]
  exact le_trans (by exact_mod_cast cost) limitD

theorem many_kept (ready : Ready l E) (bank : Bank L p A)
    (limitD : (#D:ℝ) ≤ tolerance L u) : 1.5*L/ell L ≤ #(kept L u A E D) := by
  have compare : (#A:ℝ) ≤ #(kept L u A E D) + ((#E:ℝ)+#(heavy L u A D)) := by
    exact_mod_cast (card_le_card_sdiff_add_card (s := A) (t := E ∪ heavy L u A D)).trans
      (Nat.add_le_add_left (card_union_le _ _) _)
  have one := few_heavy s limitD A
  have two := ready.1
  have three := bank.2
  rw [mul_div_assoc] at two three ⊢
  linarith only [compare,one,two,three]

theorem kept_product (pp : p.Prime) (lg : log p ≤ L) (ready : Ready l E)
    (bank : Bank L p A) (limitD : (#D:ℝ) ≤ tolerance L u) :
    p ≤ Q (kept L u A E D) := by
  have lp := s.lp
  have low : ∀ i ∈ kept L u A E D, L ≤ (i:ℝ) := by
    intro i hi
    have row := (row_info s (bank.1 (mem_kept hi).1)).2.1
    linarith only [row,lp]
  have big := (div_le_iff₀ s.ep).mp (many_kept s ready bank limitD)
  have strict : log p < #(kept L u A E D)*log L := by
    change _ < _ * ell L
    linarith only [lg,big,lp]
  have h := large_product (Nat.cast_pos (α := ℝ) |>.mpr pp.pos) lp low strict
  exact le_of_lt (by exact_mod_cast h)

#print axioms mem_cut
#print axioms sum_cuts
#print axioms mem_kept
#print axioms few_heavy
#print axioms many_kept
#print axioms kept_product
end Gap287.G23.Outer
end
