import BiasPayment
import Occupancy

/-! The finite-group comparison on the original weighted G41 sample.
Each label uses the same value T i n in all scores and prime tests. -/
noncomputable section
namespace Gap287.G41.Bias.Sample
open Finset Moment Credit
open scoped Classical

variable (b : Moment.Sample) (f : ℕ → ℝ) (prime : ∀ p : ℕ, p.Prime → 1/3 ≤ f p)

def rows : Groups (ℕ × ℕ) ℕ where
  cells := b.nodes ×ˢ range 11
  labels := fun p => labelSet b p.2
  weight := fun p => short b p.1
  hit := fun p i => (b.T i p.1).Prime
  score := fun p i => f (b.T i p.1)
  wp := fun _ _ => mul_nonneg b.wp (sq_nonneg _)
  pay := fun _ _ _ _ => prime _

def average :=
  (∑ n ∈ b.nodes, short b n * ∑ i ∈ b.labels, f (b.T i n)) / primeMass b

theorem weighted (z : ℕ × ℕ → ℝ) :
    (rows b f prime).weighted z = ∑ n ∈ b.nodes, short b n * ∑ j ∈ range 11, z (n,j) := by
  simp only [Groups.weighted, rows, sum_product, mul_sum]

theorem count_eq (n j : ℕ) :
    ((rows b f prime).C (n,j) : ℝ) = Moment.count b n j := by
  rw [countCard]
  simp [Groups.C, rows, labelSet, filter_filter]

theorem H_eq : (rows b f prime).H = primeMass b := by
  rw [Groups.H, weighted]
  simp only [count_eq, primeMass, total]

theorem O_eq : (rows b f prime).O = occupiedMass b := by
  rw [Groups.O, weighted, occupiedMass]
  refine sum_congr rfl fun n _ => congrArg (short b n * ·) ?_
  refine sum_congr rfl fun j _ => ?_
  simp only [Groups.U, present, ← count_eq b f prime, Nat.cast_eq_zero]

theorem mass_eq : (rows b f prime).mass = ∑ n ∈ b.nodes, short b n := by
  simp only [Groups.mass, rows, sum_product, sum_const, card_range, nsmul_eq_mul,
    Nat.cast_ofNat, ← mul_sum]
  ring

/-- Summing the group scores recovers every original label exactly once. -/
theorem labels_eq (z : ℕ → ℝ) :
    (rows b f prime).weighted (fun p => ∑ i ∈ labelSet b p.2, z (b.T i p.1)) /
      (rows b f prime).H = average b z := by
  rw [weighted, H_eq, average]
  congr 1
  refine sum_congr rfl fun n _ => congrArg (short b n * ·) ?_
  exact sum_fiberwise_of_maps_to b.group _

theorem mean_eq : (rows b f prime).mean = average b f := labels_eq b f prime f

theorem negative_eq : (rows b f prime).N / (rows b f prime).H =
    average b (fun z => max (-f z) 0) := labels_eq b f prime (fun z => max (-f z) 0)

variable (pos : 0 < primeMass b) (mu : average b f ≤ 0.999132)
    (debt : average b (fun z => max (-f z) 0) ≤ 0.0165)
    (q : (rows b f prime).cost ≤ -0.957132)

include pos mu debt q

theorem lower : 11 * (1/3 - 0.042 - 0.0165) ≤ (rows b f prime).O := by
  apply Groups.occupancy
  · rwa [H_eq]
  · rwa [mean_eq]
  · exact q
  · rwa [negative_eq]

theorem paid (top : primeMass b / 11 ≤ 3.194) :
    0.086 * primeMass b < income b (hitShare b) ∧ Wins b := by
  have p := (rows b f prime).payment (lower b f prime pos mu debt q) (by rwa [H_eq])
  rw [H_eq, O_eq] at p
  rw [hitShare_income]
  exact ⟨p, (wins_iff b).mpr p.le⟩

/-- No upper rate estimate is needed for the geometric conclusion. -/
theorem forced (cap : (∑ n ∈ b.nodes, short b n) ≤ 1.00001) :
    3 * (∑ n ∈ b.nodes, short b n) < income b (hitShare b) ∧
    ∃ n ∈ b.nodes, ∃ i ∈ range 11, Moment.count b n i ≠ 0 ∧
      ∃ j ∈ range 11, Moment.count b n j ≠ 0 ∧ i + 3 ≤ j ∧ j ≤ i + 8 := by
  have p := (rows b f prime).surplus (lower b f prime pos mu debt q) (by rwa [mass_eq])
  rw [mass_eq, O_eq, ← hitShare_income] at p
  exact ⟨p, Credit.surplus b (hitShare_cap b) p⟩

#print axioms lower
#print axioms paid
#print axioms forced

end Gap287.G41.Bias.Sample
