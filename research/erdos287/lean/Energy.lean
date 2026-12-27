import Frame
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Two explicit legal choices. Dropping opposite parities of free
sites pays at most the weight of each pin and a small surcharge from
the two neighbours of each prescribed zero. -/

noncomputable section
namespace Gap287.G23.Gibbs.Frame
open Finset

def total (a : ℕ → ℝ) (S : Finset ℕ) := ∑ i ∈ S, a i

variable {A : Finset (Finset ℕ)} {I T H Y Z : Finset ℕ} {a : ℕ → ℝ}
variable (nn : ∀ i, 0 ≤ a i)

include nn

theorem total_mono (sub : H ⊆ I) : total a H ≤ total a I :=
  sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => nn i)

theorem union_total (I J : Finset ℕ) : total a (I ∪ J) ≤ total a I + total a J := by
  have pos : 0 ≤ ∑ i ∈ I ∩ J, a i := sum_nonneg (fun i _ => nn i)
  exact (le_add_of_nonneg_right pos).trans (sum_union_inter (s₁ := I) (s₂ := J)).le

theorem neighbors_total
    (cost : ∀ i ∈ Z, a (i-1) + a (i+1) ≤ 2.001*a i) :
    total a (neighbors Z) ≤ 2.001*total a Z := by
  induction Z using Finset.induction_on with
  | empty => simp [neighbors,total]
  | @insert i Z hz ih =>
    have prev := ih (fun j hj => cost j (mem_insert_of_mem hj))
    have step := cost i (mem_insert_self _ _)
    unfold neighbors
    rw [biUnion_insert]
    refine (union_total nn _ _).trans ?_
    unfold total neighbors at *
    rw [sum_pair (by omega), sum_insert hz]
    linarith

theorem low_pair (a₀ : Frame A I T H Y)
    (cost : ∀ i ∈ H \ Y, a (i-1) + a (i+1) ≤ 2.001*a i) :
    total a (allSites I H Y) + total a (reserved H Y) ≤ total a I + 1.001*total a H := by
  have charge := neighbors_total nn cost
  have u := union_total nn (H ∩ Y) (neighbors (H \ Y))
  have holes : H \ Y ⊆ I := sdiff_subset.trans a₀.inside
  have z : total a (H \ Y) ≤ total a H := total_mono nn sdiff_subset
  have eq : total a (allSites I H Y) + total a (H \ Y) = total a I := sum_sdiff holes
  have costH : total a (H ∩ Y) + total a (H \ Y) = total a H :=
    sum_inter_add_sum_sdiff H Y a
  unfold reserved
  linarith

theorem low_choice (a₀ : Frame A I T H Y)
    (cost : ∀ i ∈ H \ Y, a (i-1) + a (i+1) ≤ 2.001*a i) :
    ∃ S ∈ A, 2*total a S ≤ total a I + 1.001*total a H := by
  let U := allSites I H Y
  let D := free I H Y
  let even := D.filter (fun i => i%2 = 0)
  let odd := D.filter (fun i => ¬i%2 = 0)
  have el : U \ even ∈ A := a₀.omit_free (filter_subset _ _) (sep_even D)
  have ol : U \ odd ∈ A := a₀.omit_free (filter_subset _ _) (sep_odd D)
  have he : total a (U \ even) + total a even = total a U :=
    sum_sdiff ((filter_subset _ _).trans sdiff_subset)
  have ho : total a (U \ odd) + total a odd = total a U :=
    sum_sdiff ((filter_subset _ _).trans sdiff_subset)
  have both : total a even + total a odd = total a D :=
    sum_filter_add_sum_filter_not D (fun i => i%2=0) a
  have cover : total a (U ∩ reserved H Y) + total a D = total a U :=
    sum_inter_add_sum_sdiff U (reserved H Y) a
  have le : total a (U ∩ reserved H Y) ≤ total a (reserved H Y) :=
    total_mono nn inter_subset_right
  have sum : total a U + total a (reserved H Y) ≤ total a I + 1.001*total a H :=
    low_pair nn a₀ cost
  rcases le_total (total a (U \ even)) (total a (U \ odd)) with h | h
  · exact ⟨_,el,by linarith⟩
  · exact ⟨_,ol,by linarith⟩

omit nn in
theorem reciprocal_pair {N : ℝ} (hn : 0 ≤ N) {i : ℕ} (big : 50 ≤ i) :
    N/((i-1:ℕ):ℝ) + N/((i+1:ℕ):ℝ) ≤ 2.001*(N/i) := by
  have hi : 50 ≤ (i:ℝ) := by exact_mod_cast big
  have hp : 0 < (i:ℝ) := by linarith
  have pos : 0 < (i:ℝ)-1 := by linarith
  have step : 1/((i:ℝ)-1) + 1/((i:ℝ)+1) ≤ 2.001*(1/(i:ℝ)) := by
    field_simp
    nlinarith
  rw [Nat.cast_sub (by omega : 1 ≤ i),Nat.cast_add,Nat.cast_one]
  have b := mul_le_mul_of_nonneg_left step hn
  rw [mul_add,← mul_div_assoc,← mul_div_assoc,mul_one,mul_comm (2.001:ℝ),
    ← mul_assoc,← mul_div_assoc,mul_one,mul_comm (N/i)] at b
  exact b

#print axioms neighbors_total
#print axioms low_pair
#print axioms low_choice
#print axioms reciprocal_pair
end Gap287.G23.Gibbs.Frame
