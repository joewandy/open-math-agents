import ThinExact

/-!
Freeze the requested pattern before the greedy deletion. Positions in
B are excluded from the remaining greedy search and the Fourier reserve.
-/

noncomputable section
namespace Gap287.G23.Thinning

open Finset Real
open scoped Classical


open Gap287.G23.Center
open Gap287.G23.DivisorLoss (Window)

variable {m N : ℕ} {S A B C D U W : Finset ℕ} {y δ : ℚ}

theorem choice_cost (h : Window N m) (sub : B ⊆ pool m N A)
    (size : #B ≤ N/100) : (mass B:ℝ) ≤ 0.03125 := by
  have p := DivisorLoss.window_pos h
  have count : (#B:ℝ) ≤ (N:ℝ)/100 := by
    refine (Nat.cast_le.mpr size).trans ?_
    simpa only [Nat.cast_ofNat] using (Nat.cast_div_le (α := ℝ) (m := N) (n := 100))
  rw [cast_mass]
  refine (DivisorLoss.mass_upper p (sub.trans (pool_inside m N A))).trans
    ((div_le_iff₀ (Nat.cast_pos.mpr p)).mpr ?_)
  linarith only [count,h.left]

theorem choice_budget (h : Window N m) (sub : S ⊆ Icc m N)
    (kept : ∀ n ∈ Icc m N, n ∣ modulus N → n ∈ S)
    (ain : A ⊆ Icc m N) (tiny : (#A:ℝ) ≤ (N:ℝ)/1000)
    (inside : B ⊆ pool m N A) (size : #B ≤ N/100) :
    let t := mass S - 1 - mass A/2
    mass B ≤ t ∧ t ≤ mass (pool m N A \ B) := by
  obtain ⟨lo,hi⟩ := DivisorLoss.retained h sub kept
  rw [← cast_mass] at lo hi
  have cap := reserve_small h ain tiny
  have cost := choice_cost h inside size
  have pos : (0:ℝ) ≤ mass A := Rat.cast_nonneg.mpr (mass_nonneg A)
  have eq : mass (pool m N A \ B) + mass B = mass (pool m N A) := sum_sdiff inside
  have realEq := congrArg (fun x : ℚ => (x:ℝ)) eq
  rw [Rat.cast_add] at realEq
  dsimp
  refine ⟨(Rat.cast_le (K := ℝ)).mp ?_,(Rat.cast_le (K := ℝ)).mp ?_⟩
  · push_cast
    linarith only [lo,cap,cost]
  · push_cast
    linarith only [hi,pos,cost,realEq,pool_mass h tiny]

theorem choice_greedy (inside : B ⊆ D) (want : C ⊆ B)
    (lo : mass B ≤ y) (hi : y ≤ mass (D \ B)) (dp : 0 ≤ δ)
    (step : ∀ n ∈ D, (n:ℚ)⁻¹ ≤ δ) :
    ∃ U ⊆ D, B \ U = C ∧ mass U ≤ y ∧ y ≤ mass U + δ := by
  have l : 0 ≤ y - mass (B \ C) :=
    sub_nonneg.mpr ((mass_mono sdiff_subset).trans lo)
  have r : y - mass (B \ C) ≤ mass (D \ B) :=
    (sub_le_self _ (mass_nonneg _)).trans hi
  obtain ⟨E,sub,low,high⟩ := greedy l r dp (fun i h => step i (mem_sdiff.mp h).1)
  have dis : Disjoint E (B \ C) := Disjoint.mono_left sub
    (Disjoint.mono_right sdiff_subset sdiff_disjoint)
  have eq : mass (E ∪ (B \ C)) = mass E + mass (B \ C) := sum_union dis
  refine ⟨E ∪ (B \ C),union_subset (sub.trans sdiff_subset) (sdiff_subset.trans inside),
    ?_,by linarith only [eq,low],by linarith only [eq,high]⟩
  ext i
  simp only [mem_sdiff,mem_union]
  constructor
  · rintro ⟨ib,no⟩
    by_contra miss
    exact no (Or.inr ⟨ib,miss⟩)
  · intro ic
    have ib := want ic
    refine ⟨ib,?_⟩
    rintro (he | ⟨_,no⟩)
    · exact (mem_sdiff.mp (sub he)).2 ib
    · exact no ic

theorem choice_intersection (b : B ⊆ S) (dis : Disjoint B W) (fixed : B \ U = C) :
    (S \ (U ∪ W)) ∩ B = C := by
  rw [← fixed]
  ext i
  simp only [mem_inter,mem_sdiff,mem_union]
  constructor
  · rintro ⟨⟨_,no⟩,ib⟩
    exact ⟨ib,fun u => no (Or.inl u)⟩
  · rintro ⟨ib,no⟩
    exact ⟨⟨b ib,fun h => h.elim no (disjoint_left.mp dis ib)⟩,ib⟩

#print axioms choice_cost
#print axioms choice_budget
#print axioms choice_greedy
#print axioms choice_intersection
end Gap287.G23.Thinning
end
