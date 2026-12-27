import ThinGreedy
import ThinBounds

/-!
The quantitative thinning theorem and its exact-mass consequence.
The denominator 2^|A| counts possible corrections on the reserve.
The final result preserves every selected odd site and endpoint in
addition to every selected nondivisor.
-/

noncomputable section
namespace Gap287.G23.Thinning

open Finset Real
open scoped Classical


theorem thin_count {N m : ℕ} {S A : Finset ℕ}
    [NeZero (Nat.lcmUpto (DivisorLoss.limit N))]
    (big : 10^18 ≤ Real.log N) (left : 0.32*(N:ℝ) ≤ m) (right : (m:ℝ) ≤ (N:ℝ)/3)
    (sub : S ⊆ Icc m N)
    (kept : ∀ n ∈ Icc m N, n ∣ Nat.lcmUpto (DivisorLoss.limit N) → n ∈ S)
    (covers : ∀ n, m ≤ n → n+1 ≤ N → n ∈ S ∨ n+1 ∈ S)
    (grid : ∃ z : ℤ, ((Nat.lcmUpto (DivisorLoss.limit N)):ℚ)*Center.mass S = z)
    (sites : ∀ n ∈ A, Even n ∧ n ∣ Nat.lcmUpto (DivisorLoss.limit N) ∧ N ≤ 2*n ∧ n < N)
    (protect : ∀ n ∈ A, n-1 ∈ S ∧ n+1 ∈ S)
    (tiny : (#A:ℝ) ≤ (N:ℝ)/1000) (enough : 8 ≤ #A) :
    (1 - Center.tail (modulus N) N A) / (modulus N:ℝ) ≤
      (#(results m N (modulus N) S):ℝ) / 2^#A := by
  have h : DivisorLoss.Window N m := ⟨big,left,right⟩
  have a := reserve_eligible h kept sites protect
  have d := pool_eligible (A := A) h kept
  have ain : A ⊆ Icc m N := fun n hn => sub (a n hn).2.2.2.2.1
  obtain ⟨cap,low,high⟩ := target_bounds h sub kept ain tiny
  have data : ∀ n ∈ A, n ∣ modulus N ∧ N ≤ 4*n ∧ n ≤ N := by
    intro n hn
    obtain ⟨_,dv,l,r⟩ := sites n hn
    exact ⟨dv,by omega,r.le⟩
  obtain ⟨U,hu,b⟩ := corrections (big_nat h) data cap (reserve_wide h ain enough)
    grid (fun n hn => (d n hn).2.1) (fun _ hn => window_step h (pool_inside m N A hn))
    low high
  have dis : Disjoint U A := Disjoint.mono_left hu sdiff_disjoint
  have size := correction_count covers a (fun n hn => d n (hu hn)) dis
  exact b.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr size) (by positivity))

theorem thin_valid {N m : ℕ} {S A : Finset ℕ}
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
    ∃ V, valid m N (modulus N) S V := by
  have b := thin_count big left right sub kept covers grid sites protect tiny enough
  have qp : (0:ℝ) < modulus N := Nat.cast_pos.mpr (Nat.lcmUpto_pos _)
  have h := (div_pos (sub_pos.mpr tail) qp).trans_le b
  have live : (results m N (modulus N) S).Nonempty := by
    by_contra fail
    rw [not_nonempty_iff_eq_empty.mp fail,card_empty,Nat.cast_zero,zero_div] at h
    exact lt_irrefl _ h
  obtain ⟨V,hv⟩ := live
  exact ⟨V,(mem_filter.mp hv).2⟩

theorem thin {N m : ℕ} {S A : Finset ℕ}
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
    ∃ V ⊆ S, Center.mass V = 1 ∧ (∀ n, m ≤ n → n+1 ≤ N → n ∈ V ∨ n+1 ∈ V) ∧
      ∀ n ∈ S, ¬ n ∣ Nat.lcmUpto (DivisorLoss.limit N) → n ∈ V := by
  obtain ⟨V,inside,hit,cov,fixed⟩ :=
    thin_valid big left right sub kept covers grid sites protect tiny enough tail
  exact ⟨V,inside,hit,cov,fun n hn no => fixed n hn (Or.inl no)⟩

#print axioms thin_count
#print axioms thin_valid
#print axioms thin
end Gap287.G23.Thinning
end
