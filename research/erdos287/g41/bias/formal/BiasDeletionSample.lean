import BiasDeletion
import BiasSample

/-! Apply deletion to the original G41 labels. The composite score is the
entire nonprime sum at the same point, without clipping or resampling. -/
noncomputable section
namespace Gap287.G41.Bias
open Finset
open scoped Classical

namespace Groups
variable {ι α : Type*} (b : Groups ι α)

def nonprime (i : ι) := ∑ a ∈ b.labels i, if b.hit i a then 0 else b.score i a

def deletion : Deletion.Sample ι where
  cells := b.cells
  weight := fun i => b.weight i / 11
  C := b.C
  Z := fun i => b.nonprime i / b.scale
  wp := fun i hi => div_nonneg (b.wp i hi) (by norm_num)

private theorem scaled (z : ι → ℝ) : b.deletion.E z = b.weighted z / 11 := by
  conv_rhs => rw [weighted, div_eq_mul_inv, sum_mul]
  exact sum_congr rfl fun i _ => by simp only [deletion]; ring

theorem deletion_t : b.deletion.t = b.scale := b.scaled (fun i => (b.C i : ℝ))

theorem deletion_m : b.deletion.m = b.mass := by
  rw [Deletion.Sample.m, scaled]
  simp [weighted, mass]

theorem deletion_neg (pos : 0 < b.H) : b.deletion.neg ≤ b.N / b.H := by
  have sp : 0 ≤ b.scale := div_nonneg pos.le (by norm_num)
  rw [N, ← normalize]
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (div_nonneg (b.wp i hi) (by norm_num))
  change max (-(b.nonprime i / b.scale)) 0 ≤ b.negative i / b.scale
  apply max_le
  · rw [← neg_div]
    apply div_le_div_of_nonneg_right _ sp
    rw [nonprime, ← sum_neg_distrib]
    refine sum_le_sum fun a _ => ?_
    split
    · rw [neg_zero]; exact le_max_right _ _
    · exact le_max_left _ _
  exact div_nonneg (sum_nonneg fun _ _ => le_max_right _ _) sp

variable (hit : ∀ i, ∀ a ∈ b.labels i, b.hit i a → b.score i a = 1/3)
include hit

theorem split_score (i : ι) : b.Y i = (b.C i : ℝ) / 3 + b.nonprime i := by
  have cnt : (b.C i : ℝ) = ∑ a ∈ b.labels i, if b.hit i a then (1:ℝ) else 0 := by
    simp [C]
  rw [cnt, div_eq_mul_inv, sum_mul, nonprime, ← sum_add_distrib]
  refine sum_congr rfl fun a ha => ?_
  by_cases p : b.hit i a
  · rw [if_pos p, if_pos p, add_zero, ← div_eq_mul_inv, hit i a ha p]
  rw [if_neg p, if_neg p, zero_mul, zero_add]

theorem deletion_mean (pos : 0 < b.H) : b.deletion.E b.deletion.Z = b.mean - 1/3 := by
  have score : b.weighted b.Y = b.H/3 + b.weighted b.nonprime := by
    unfold H weighted
    rw [div_eq_mul_inv, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [b.split_score hit]
    ring
  rw [show b.deletion.E b.deletion.Z = b.weighted b.nonprime / b.H from b.normalize b.nonprime,
    mean, score, add_div, show b.H/3/b.H = 1/3 by field_simp]
  ring

theorem deletion_theta (pos : 0 < b.H) : b.deletion.theta = b.excess := by
  rw [← b.theta_eq pos, theta, Deletion.Sample.theta, deletion_t]
  refine sum_congr rfl fun i _ => ?_
  simp only [deletion, Deletion.U, b.split_score hit i, add_div, div_div]
  by_cases p : 0 < b.C i <;> simp [p]

theorem deletion_occ (lo : 3.187 ≤ b.scale) (hi : b.scale ≤ 3.194)
    (mass : 0.99999 ≤ b.mass) (mu : b.mean ≤ 0.999132)
    (debt : b.N / b.H ≤ 0.016108) (d : b.deletion.D ≤ 0.02745) :
    11 * (1/3 - 0.042 - 0.0165) ≤ b.O := by
  have pos : 0 < b.H := by unfold scale at lo; linarith only [lo]
  have small : b.excess ≤ 0.042 := by
    rw [← b.deletion_theta hit pos]
    apply b.deletion.sufficient (by rwa [deletion_t]) (by rwa [deletion_t])
      ((b.deletion_neg pos).trans debt) (by rwa [deletion_m]) _ d
    rw [b.deletion_mean hit pos]
    linarith only [mu]
  linarith only [b.accounting pos, small, debt]

end Groups

namespace Sample
open Moment Credit

variable (b : Moment.Sample) (f : ℕ → ℝ) (prime : ∀ p : ℕ, p.Prime → f p = 1/3)

theorem deletion_rate : (rows b f (fun p hp => (prime p hp).ge)).deletion.t = primeMass b / 11 := by
  rw [Groups.deletion_t, Groups.scale, H_eq]

variable (lo : 3.187 ≤ primeMass b / 11) (hi : primeMass b / 11 ≤ 3.194)
    (mass : 0.99999 ≤ ∑ n ∈ b.nodes, short b n) (mu : average b f ≤ 0.999132)
    (debt : average b (fun z => max (-f z) 0) ≤ 0.016108)
    (d : (rows b f (fun p hp => (prime p hp).ge)).deletion.D ≤ 0.02745)

include lo hi mass mu debt d

theorem deletion_lower : 11 * (1/3 - 0.042 - 0.0165) ≤ (rows b f (fun p hp => (prime p hp).ge)).O := by
  apply Groups.deletion_occ
  · exact fun _ _ _ hp => prime _ hp
  · rwa [Groups.scale, H_eq]
  · rwa [Groups.scale, H_eq]
  · rwa [mass_eq]
  · rwa [mean_eq]
  · rwa [negative_eq]
  · exact d

theorem deletion_paid : 0.086 * primeMass b < income b (hitShare b) ∧ Wins b := by
  have p := (rows b f (fun p hp => (prime p hp).ge)).payment
    (deletion_lower b f prime lo hi mass mu debt d) (by rwa [H_eq])
  rw [H_eq, O_eq] at p
  rw [hitShare_income]
  exact ⟨p, (wins_iff b).mpr p.le⟩

theorem deletion_forced (cap : (∑ n ∈ b.nodes, short b n) ≤ 1.00001) :
    3 * (∑ n ∈ b.nodes, short b n) < income b (hitShare b) ∧
    ∃ n ∈ b.nodes, ∃ i ∈ range 11, Moment.count b n i ≠ 0 ∧
      ∃ j ∈ range 11, Moment.count b n j ≠ 0 ∧ i + 3 ≤ j ∧ j ≤ i + 8 := by
  have p := (rows b f (fun p hp => (prime p hp).ge)).surplus
    (deletion_lower b f prime lo hi mass mu debt d) (by rwa [mass_eq])
  rw [mass_eq, O_eq, ← hitShare_income] at p
  exact ⟨p, Credit.surplus b (hitShare_cap b) p⟩

end Sample

#check Sample.deletion_paid
#check Sample.deletion_forced
#print axioms Sample.deletion_rate
#print axioms Groups.deletion_neg
#print axioms Groups.deletion_mean
#print axioms Groups.deletion_theta
#print axioms Sample.deletion_paid
#print axioms Sample.deletion_forced

end Gap287.G41.Bias
