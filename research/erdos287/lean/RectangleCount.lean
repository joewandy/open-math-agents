import Concentration

/-!
Finite rectangles. Too few exceptional cells force a large set of
rows with pairwise overlap. A lower bound on the exceptional count
gives a sum of squares estimate stable under arbitrary erasure.
-/

open Finset
open scoped Classical
namespace Gap287.G23.Rect

variable {A B : Finset ℕ} {q : ℕ → ℕ → Prop} {p : ℕ} {T : ℝ}
    {z : ℕ → ℕ → ℤ} {D : Finset (ℕ × ℕ)}

noncomputable def quietCols (B : Finset ℕ) (q : ℕ → ℕ → Prop) (r : ℕ) :=
  B.filter (q r)

noncomputable def outside (A B : Finset ℕ) (q : ℕ → ℕ → Prop) :=
  (A ×ˢ B).filter (fun e => ¬ q e.1 e.2)

theorem count_outside (A B : Finset ℕ) (q : ℕ → ℕ → Prop) :
    #(outside A B q) = ∑ r ∈ A, (#B - #(quietCols B q r)) := by
  rw [outside, card_filter, sum_product]
  refine sum_congr rfl fun r _ => ?_
  have h := card_filter_add_card_filter_not (s := B) (q r)
  unfold quietCols
  rw [card_filter, card_filter] at h
  rw [card_filter, ← h, Nat.add_sub_cancel_left]

/-- If less than one sixteenth of all cells are outside, more than
three quarters of all rows have more than three quarters of their
cells quiet. Every two of those rows share over half the columns. -/
theorem overlap_of_few (few : 16*#(outside A B q) < #A * #B) :
    ∃ G ⊆ A, 3*#A < 4*#G ∧
      (∀ r ∈ G, 3*#B < 4*#(quietCols B q r)) ∧
      (∀ r ∈ G, ∀ i ∈ G, #B < 2*#(quietCols B q r ∩ quietCols B q i)) := by
  let G := A.filter (fun r => 3*#B < 4*#(quietCols B q r))
  have sub : G ⊆ A := filter_subset _ _
  have high (r) (rg : r ∈ G) : 3*#B < 4*#(quietCols B q r) := (mem_filter.mp rg).2
  have cost : #(A \ G) * #B ≤ 4*#(outside A B q) := by
    rw [count_outside, mul_sum]
    calc
      _ = ∑ _r ∈ A \ G, #B := by simp
      _ ≤ ∑ r ∈ A \ G, 4*(#B - #(quietCols B q r)) := by
        refine sum_le_sum fun r hr => ?_
        obtain ⟨ra, ng⟩ := mem_sdiff.mp hr
        have lo : 4*#(quietCols B q r) ≤ 3*#B :=
          not_lt.mp fun gt => ng (mem_filter.mpr ⟨ra, gt⟩)
        omega
      _ ≤ _ := sum_le_sum_of_subset sdiff_subset
  have lt : 4 * #(A \ G) < #A := by
    apply Nat.lt_of_mul_lt_mul_right (a := #B)
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left 4 cost).trans_lt (by simpa [← mul_assoc] using few)
  have count := card_sdiff_add_card_eq_card sub
  refine ⟨G, sub, by omega, high, ?_⟩
  intro r rg i ig
  have inside (j) : quietCols B q j ⊆ B := filter_subset _ _
  have cap := card_le_card (union_subset (inside r) (inside i))
  have inc := card_union_add_card_inter (quietCols B q r) (quietCols B q i)
  have hr := high r rg
  have hi := high i ig
  omega

/-- This is the strict inequality, so equality at the threshold is
available to the energy bound. -/
def quiet (p : ℕ) (T : ℝ) (z : ℕ → ℕ → ℤ) (r s : ℕ) : Prop :=
  2*T*(z r s).natAbs < p

/-- Erasures may include entries outside the rectangle. -/
theorem remaining_count (many : #A * #B ≤ 16*#(outside A B q))
    (erase : 32*#D ≤ #A * #B) : #A * #B ≤ 32*#(outside A B q \ D) := by
  have sub : outside A B q ⊆ (outside A B q \ D) ∪ D := by
    intro e he
    by_cases hd : e ∈ D
    · exact mem_union.mpr (Or.inr hd)
    · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨he,hd⟩))
  have h := (card_le_card sub).trans (card_union_le _ _)
  omega

/-- Sum of the squared normalized representatives on the surviving cells. -/
noncomputable def energy (p : ℕ) (z : ℕ → ℕ → ℤ) (E : Finset (ℕ × ℕ)) : ℝ :=
  ∑ e ∈ E, ((z e.1 e.2 : ℝ)/p)^2

theorem energy_bound (pp : 0 < p) (tp : 0 < T)
    (many : #A * #B ≤ 16*#(outside A B (quiet p T z)))
    (erase : 32*#D ≤ #A * #B) :
    (#A:ℝ) * #B / (128*T^2) ≤ energy p z ((A ×ˢ B) \ D) := by
  let E := outside A B (quiet p T z) \ D
  have pos : (0:ℝ) < p := by exact_mod_cast pp
  have cost (e : ℕ × ℕ) (he : e ∈ E) :
      (1:ℝ) ≤ 4*T^2 * ((z e.1 e.2:ℝ)/p)^2 := by
    have h : (p:ℝ) ≤ 2*T*(z e.1 e.2).natAbs :=
      not_lt.mp (mem_filter.mp (mem_sdiff.mp he).1).2
    rw [div_pow, ← mul_div_assoc]
    apply (one_le_div₀ (by positivity)).mpr
    calc
      _ ≤ (2*T*(z e.1 e.2).natAbs)^2 := pow_le_pow_left₀ pos.le h _
      _ = _ := by rw [Nat.cast_natAbs, Int.cast_abs, mul_pow, sq_abs]; ring
  have sub : E ⊆ (A ×ˢ B) \ D := sdiff_subset_sdiff (filter_subset _ _) (Subset.refl _)
  have bound : (#E:ℝ) ≤ 4*T^2 * energy p z ((A ×ˢ B) \ D) := by
    unfold energy
    rw [mul_sum]
    calc
      _ = ∑ _e ∈ E, (1:ℝ) := by simp
      _ ≤ ∑ e ∈ E, 4*T^2 * ((z e.1 e.2:ℝ)/p)^2 := sum_le_sum cost
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
  have kept : (#A:ℝ) * #B ≤ 32*#E := by exact_mod_cast remaining_count many erase
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [kept, bound]

#print axioms count_outside
#print axioms overlap_of_few
#print axioms remaining_count
#print axioms energy_bound
end Gap287.G23.Rect
