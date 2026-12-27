import ChoiceGreedy

/-!
An arbitrary subset of any set of at most floor(N/100) positions
from the safe pool can be prescribed as the intersection with the
result. Distinct patterns require distinct final subsets.
-/

noncomputable section
namespace Gap287.G23.Thinning

open Finset Real
open scoped Classical


theorem choose_pattern {N m : ℕ} {S A : Finset ℕ}
    [NeZero (Nat.lcmUpto (DivisorLoss.limit N))]
    (big : 10^18 ≤ Real.log N) (left : 0.32*(N:ℝ) ≤ m) (right : (m:ℝ) ≤ (N:ℝ)/3)
    (sub : S ⊆ Icc m N)
    (kept : ∀ n ∈ Icc m N, n ∣ Nat.lcmUpto (DivisorLoss.limit N) → n ∈ S)
    (covers : ∀ n, m ≤ n → n+1 ≤ N → n ∈ S ∨ n+1 ∈ S)
    (grid : ∃ z : ℤ, ((Nat.lcmUpto (DivisorLoss.limit N)):ℚ)*Center.mass S = z)
    (sites : ∀ n ∈ A, Even n ∧ n ∣ Nat.lcmUpto (DivisorLoss.limit N) ∧ N ≤ 2*n ∧ n < N)
    (protect : ∀ n ∈ A, n-1 ∈ S ∧ n+1 ∈ S)
    (tiny : (#A:ℝ) ≤ (N:ℝ)/1000) (enough : 8 ≤ #A)
    (tail : Center.tail (Nat.lcmUpto (DivisorLoss.limit N)) N A < 1)
    {B C : Finset ℕ} (inside : B ⊆ pool m N A) (size : #B ≤ N/100) (want : C ⊆ B) :
    ∃ V ∈ results m N (modulus N) S, V ∩ B = C := by
  have h : DivisorLoss.Window N m := ⟨big,left,right⟩
  have a := reserve_eligible h kept sites protect
  have d := pool_eligible (A := A) h kept
  have ain : A ⊆ Icc m N := fun n hn => sub (a n hn).2.2.2.2.1
  have bin : B ⊆ S := fun n hn => (d n (inside hn)).2.2.2.2.1
  obtain ⟨lo,hi⟩ := choice_budget h sub kept ain tiny inside size
  obtain ⟨U,u,fixed,low,high⟩ :=
    choice_greedy inside want lo hi (show (0:ℚ) ≤ 4/N by positivity)
      (fun _ hn => window_step h (pool_inside m N A hn))
  obtain ⟨xp,xc,near⟩ := central_remainder (reserve_wide h ain enough) low high
  have gr := remaining_grid grid (U := U) (fun n hn => (d n (u hn)).2.1)
  have data : ∀ n ∈ A, n ∣ modulus N ∧ N ≤ 4*n ∧ n ≤ N := by
    intro n hn
    obtain ⟨_,dv,l,r⟩ := sites n hn
    exact ⟨dv,by omega,r.le⟩
  obtain ⟨W,w,eq⟩ := Center.exact_mass (big_nat h) data
    (target_bounds h sub kept ain tiny).1 gr xp xc near tail
  have ud : Disjoint U A := Disjoint.mono_left u sdiff_disjoint
  have bd : Disjoint B A := Disjoint.mono_left inside sdiff_disjoint
  have add : Center.mass (U ∪ W) = Center.mass U + Center.mass W :=
    sum_union (Disjoint.mono_right w ud)
  have ok : ∀ n ∈ U ∪ W, eligible m N (modulus N) S n := by
    intro n hn
    exact (mem_union.mp hn).elim (fun j => d n (u j)) (fun j => a n (w j))
  have good := deletion covers ok (by linarith only [add,eq])
  refine ⟨S \ (U ∪ W),mem_filter.mpr ⟨mem_powerset.mpr good.1,good⟩,?_⟩
  exact choice_intersection bin (Disjoint.mono_right w bd) fixed

theorem choice_positions {N m : ℕ} {A : Finset ℕ} (h : DivisorLoss.Window N m)
    (tiny : (#A:ℝ) ≤ (N:ℝ)/1000) : ∃ B ⊆ pool m N A, #B = N/100 := by
  have lower : N/100 ≤ #(pool m N A) := by
    apply (Nat.cast_le (α := ℝ)).mp
    apply (Nat.cast_div_le (α := ℝ) (m := N) (n := 100)).trans
    push_cast
    linarith only [pool_size h tiny,DivisorLoss.huge h.large]
  have nonempty : 0 < #((pool m N A).powersetCard (N/100)) := by
    rw [card_powersetCard]
    exact Nat.choose_pos lower
  obtain ⟨B,hb⟩ := card_pos.mp nonempty
  exact ⟨B,mem_powersetCard.mp hb⟩

theorem choose_count {N m : ℕ} {S A : Finset ℕ}
    [NeZero (Nat.lcmUpto (DivisorLoss.limit N))]
    (big : 10^18 ≤ Real.log N) (left : 0.32*(N:ℝ) ≤ m) (right : (m:ℝ) ≤ (N:ℝ)/3)
    (sub : S ⊆ Icc m N)
    (kept : ∀ n ∈ Icc m N, n ∣ Nat.lcmUpto (DivisorLoss.limit N) → n ∈ S)
    (covers : ∀ n, m ≤ n → n+1 ≤ N → n ∈ S ∨ n+1 ∈ S)
    (grid : ∃ z : ℤ, ((Nat.lcmUpto (DivisorLoss.limit N)):ℚ)*Center.mass S = z)
    (sites : ∀ n ∈ A, Even n ∧ n ∣ Nat.lcmUpto (DivisorLoss.limit N) ∧ N ≤ 2*n ∧ n < N)
    (protect : ∀ n ∈ A, n-1 ∈ S ∧ n+1 ∈ S)
    (tiny : (#A:ℝ) ≤ (N:ℝ)/1000) (enough : 8 ≤ #A)
    (tail : Center.tail (Nat.lcmUpto (DivisorLoss.limit N)) N A < 1) :
    2^(N/100) ≤ #(results m N (modulus N) S) := by
  obtain ⟨B,inside,size⟩ := choice_positions ⟨big,left,right⟩ tiny
  have maps : B.powerset ⊆ (results m N (modulus N) S).image (fun V => V ∩ B) := by
    intro C hc
    exact mem_image.mpr (choose_pattern big left right sub kept covers grid sites protect
      tiny enough tail inside size.le (mem_powerset.mp hc))
  have bound := (card_le_card maps).trans card_image_le
  rwa [card_powerset,size] at bound

#print axioms choose_pattern
#print axioms choice_positions
#print axioms choose_count
end Gap287.G23.Thinning
end
