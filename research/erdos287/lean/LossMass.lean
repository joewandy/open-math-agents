import LossEstimate
import LossWindow

/-!
A set retaining all the divisors can lose only the reciprocal weight
of the exceptional sites. The estimate allows all other sites to be
chosen arbitrarily.
-/

noncomputable section
namespace Gap287.G23.DivisorLoss

open Finset Real
open scoped Classical


variable {N m : ℕ} {S : Finset ℕ}

theorem missing_subset (pos : 0 < m)
    (kept : ∀ n ∈ Icc m N, n ∣ Nat.lcmUpto (limit N) → n ∈ S) :
    Icc m N \ S ⊆ lost N (limit N) := by
  intro n hn
  obtain ⟨inside,no⟩ := mem_sdiff.mp hn
  obtain ⟨lo,up⟩ := mem_Icc.mp inside
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨pos.trans_le lo,up⟩,fun h => no (kept n inside h)⟩

theorem missing_weight (h : Window N m)
    (kept : ∀ n ∈ Icc m N, n ∣ Nat.lcmUpto (limit N) → n ∈ S) :
    mass (Icc m N \ S) ≤ 0.041 := by
  have p := window_pos h
  have bound : (#(Icc m N \ S):ℝ) ≤ 0.013*N :=
    (Nat.cast_le.mpr (card_le_card (missing_subset p kept))).trans (loss_scaled (scale h.large))
  refine (mass_upper p sdiff_subset).trans ((div_le_iff₀ (Nat.cast_pos.mpr p)).mpr ?_)
  linarith only [bound,h.left,huge h.large]

theorem retained (h : Window N m) (sub : S ⊆ Icc m N)
    (kept : ∀ n ∈ Icc m N, n ∣ Nat.lcmUpto (limit N) → n ∈ S) :
    1.04 ≤ mass S ∧ mass S ≤ 1.15 := by
  obtain ⟨lo,hi⟩ := full_window h
  have eq : mass (Icc m N \ S) + mass S = mass (Icc m N) := sum_sdiff sub
  exact ⟨by linarith only [eq,lo,missing_weight h kept],(mass_mono sub).trans hi⟩

theorem selected_mass (big : 10^18 ≤ log N)
    (left : 0.32*(N:ℝ) ≤ m) (right : (m:ℝ) ≤ (N:ℝ)/3)
    (sub : S ⊆ Icc m N) (kept : ∀ n ∈ Icc m N, n ∣ Nat.lcmUpto (limit N) → n ∈ S) :
    1.02 ≤ ∑ n ∈ S, 1/(n:ℝ) ∧ (∑ n ∈ S, 1/(n:ℝ)) ≤ 1.15 := by
  obtain ⟨lo,hi⟩ := retained ⟨big,left,right⟩ sub kept
  exact ⟨le_trans (by norm_num) lo,hi⟩

#print axioms missing_subset
#print axioms missing_weight
#print axioms retained
#print axioms selected_mass
end Gap287.G23.DivisorLoss
end
