import Restore

/-!
Expanded checks for arbitrary new interior choices, existence of the
model and failure of exact mass on the old interval and all its cuts.
-/
open Finset Gap287 G24.Cuts

example :
    ∃ W : Finset ℕ, W ⊆ Icc 456597589 1390679554 ∧
      (∀ j, 456597589 ≤ j → j+1 ≤ 1390679554 → j ∈ W ∨ j+1 ∈ W) ∧
      Four W ∧ 1 < ∑ n ∈ W, 1/(n:ℝ) := model

example {l u : ℕ} {W : Finset ℕ} (lo : 456597589 ≤ l) (hi : u ≤ 1390679554)
    (room : 1 ≤ ∑ i ∈ Icc l u, 1/(i:ℝ))
    (inside : W ⊆ Icc l u)
    (hit : ∀ j, l ≤ j → j+1 ≤ u → j ∈ W ∨ j+1 ∈ W)
    (t : 65228227 ∣ ∑ j ∈ (Icc 7 21).filter (fun i => 65228227*i ∈ W), 232792560/j)
    (v : 63212707 ∣ ∑ j ∈ (Icc 8 22).filter (fun i => 63212707*i ∈ W), 232792560/j)
    (r₁ : 1043651633 ∣ ∑ j ∈ (Icc 1 1).filter (fun i => 1043651633*i ∈ W), 232792560/j)
    (s₁ : 884977897 ∣ ∑ j ∈ (Icc 1 1).filter (fun i => 884977897*i ∈ W), 232792560/j) :
    l = 456597589 ∧ u = 1390679554 ∧ 456597589 ∈ W ∧ 1390679554 ∈ W ∧
    913195178 ∉ W := by
  have h : Four W := ⟨t,v,r₁,s₁⟩
  obtain ⟨x,y⟩ := all_cuts lo hi room inside hit h
  exact ⟨x,y,forced lo hi room hit h⟩

example {l u : ℕ} {W : Finset ℕ}
    (lo : 456597589 ≤ l) (hi : u ≤ 1390679554)
    (inside : W ⊆ Icc l u)
    (hit : ∀ j, l ≤ j → j+1 ≤ u → j ∈ W ∨ j+1 ∈ W)
    (total : ∑ n ∈ W, 1/(n:ℝ) = 1) : False :=
  no_exact lo hi inside hit total

#print axioms Gap287.G24.Cuts.read
#print axioms Gap287.G24.Cuts.quotient
#print axioms Gap287.G24.Cuts.leftMask
#print axioms Gap287.G24.Cuts.rightMask
#print axioms Gap287.G24.Cuts.off
#print axioms Gap287.G24.Cuts.core
#print axioms Gap287.G24.Cuts.forced
#print axioms Gap287.G24.Cuts.all_cuts
#print axioms Gap287.G24.Cuts.fifth
#print axioms Gap287.G24.Cuts.through
#print axioms Gap287.G24.Cuts.check
#print axioms Gap287.G24.Cuts.legal
#print axioms Gap287.G24.Cuts.lower
#print axioms Gap287.G24.Cuts.room
#print axioms Gap287.G24.Cuts.dense
#print axioms Gap287.G24.Cuts.model
#print axioms Gap287.G24.Cuts.prime_p
#print axioms Gap287.G24.Cuts.prime_q
#print axioms Gap287.G24.Cuts.prime_r
#print axioms Gap287.G24.Cuts.prime_s
#print axioms Gap287.G24.Cuts.prime_c
#print axioms Gap287.G24.Cuts.exact_row
#print axioms Gap287.G24.Cuts.no_exact
