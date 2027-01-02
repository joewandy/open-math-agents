import Pivot
import BiasSample

/-! Split the signed deficit on the original sample according to the
least prime divisor of the last surviving label. -/
noncomputable section
namespace Gap287.G41.Bias
open Finset
open scoped Classical

namespace Groups
variable {ι α : Type*} (g : Groups ι α)

def emptyDeficit := ∑ i ∈ g.cells, g.weight i / 11 *
  (if g.C i = 0 then 1 - g.Y i / g.scale else 0)

theorem excess_split (pos : 0 < g.H) :
    g.excess = g.mean - g.mass + g.emptyDeficit := by
  have m : g.mass = ∑ i ∈ g.cells, g.weight i / 11 := by
    simp only [mass, div_eq_mul_inv, sum_mul]
  rw [← g.theta_eq pos, theta, mean, ← normalize, m, emptyDeficit,
    ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases z : g.C i = 0
  · rw [if_neg (by omega : ¬0 < g.C i), if_pos z]
    ring
  rw [if_pos (Nat.pos_of_ne_zero z), if_neg z]
  ring
end Groups

namespace Sample
open Moment Credit

variable (b : Moment.Sample) (f : ℕ → ℝ) (mark : ℕ)

def values (p : ℕ × ℕ) (i : ℕ) := b.T i p.1

def deficit (p : ℕ × ℕ) :=
  1 - (∑ i ∈ labelSet b p.2, f (values b p i)) / (primeMass b / 11)

def unmarked :=
  ∑ p ∈ b.nodes ×ˢ range 11, short b p.1 / 11 *
    (if (Pivot.pool (labelSet b p.2) (values b p) mark).card = 0 then (1 : ℝ) else 0)

def bill (test : ℕ → Prop) :=
  ∑ p ∈ b.nodes ×ˢ range 11, short b p.1 / 11 *
    Pivot.term (labelSet b p.2) (values b p) mark test (deficit b f p)

structure Setup : Prop where
  prime : ∀ x : ℕ, x.Prime → 1/3 ≤ f x
  support : ∀ n ∈ b.nodes, ∀ i ∈ b.labels, (b.T i n).minFac ≤ mark → f (b.T i n) = 0
  window : ∀ p ∈ b.nodes ×ˢ range 11, Pivot.Window (labelSet b p.2) (values b p) mark

variable (a : Setup b f mark)

include a
theorem unmarked_deficit {p : ℕ × ℕ} (hp : p ∈ b.nodes ×ˢ range 11)
    (no : Pivot.pool (labelSet b p.2) (values b p) mark = ∅) : deficit b f p = 1 := by
  have zero : (∑ i ∈ labelSet b p.2, f (values b p i)) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    apply a.support _ (mem_product.mp hp).1 i (mem_filter.mp hi).1
    exact le_of_not_gt (filter_eq_empty_iff.mp no hi)
  rw [deficit, zero, zero_div, sub_zero]

theorem pivot_split :
    (rows b f a.prime).emptyDeficit = unmarked b mark +
      bill b f mark (fun k => 9 ≤ k) + bill b f mark (fun k => 2 ≤ k ∧ k ≤ 8) := by
  rw [Groups.emptyDeficit, Groups.scale, H_eq, unmarked, bill, bill,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  have cnt : (rows b f a.prime).C p =
      ((labelSet b p.2).filter (fun i => (values b p i).Prime)).card := by
    rw [Groups.C]
    apply congrArg Finset.card
    exact filter_congr_decidable (labelSet b p.2) (fun i => (values b p i).Prime)
      (fun _ => Classical.propDecidable _)
  rw [← mul_add, ← mul_add, cnt]
  exact congrArg (short b p.1 / 11 * ·)
    (Pivot.split (a.window p hp) (deficit b f p) (unmarked_deficit b f mark a hp))

variable (pos : 0 < primeMass b) (mass : 0.99999 ≤ ∑ n ∈ b.nodes, short b n)
  (mu : average b f ≤ 0.999132)
  (none : unmarked b mark ≤ 0.001345)
  (many : bill b f mark (fun k => 9 ≤ k) ≤ 0.0010)
  (few : bill b f mark (fun k => 2 ≤ k ∧ k ≤ 8) ≤ 0.0405)

include pos mass mu none many few

theorem pivot_excess : (rows b f a.prime).excess ≤ 0.041987 := by
  rw [Groups.excess_split _ (by rwa [H_eq]), mean_eq, mass_eq, pivot_split b f mark a]
  linarith only [mass, mu, none, many, few]

variable (debt : average b (fun z => max (-f z) 0) ≤ 0.016108)
include debt

theorem pivot_lower : 11 * (1/3 - 0.042 - 0.0165) ≤ (rows b f a.prime).O := by
  have charge := (rows b f a.prime).accounting (by rwa [H_eq])
  rw [negative_eq] at charge
  linarith only [charge, pivot_excess b f mark a pos mass mu none many few, debt]

theorem pivot_paid (top : primeMass b / 11 ≤ 3.194) :
    0.086 * primeMass b < income b (hitShare b) ∧ Wins b := by
  have p := (rows b f a.prime).payment
    (pivot_lower b f mark a pos mass mu none many few debt) (by rwa [H_eq])
  rw [H_eq, O_eq] at p
  rw [hitShare_income]
  exact ⟨p, (wins_iff b).mpr p.le⟩

theorem pivot_forced (cap : (∑ n ∈ b.nodes, short b n) ≤ 1.00001) :
    3 * (∑ n ∈ b.nodes, short b n) < income b (hitShare b) ∧
    ∃ n ∈ b.nodes, ∃ i ∈ range 11, Moment.count b n i ≠ 0 ∧
      ∃ j ∈ range 11, Moment.count b n j ≠ 0 ∧ i + 3 ≤ j ∧ j ≤ i + 8 := by
  have p := (rows b f a.prime).surplus
    (pivot_lower b f mark a pos mass mu none many few debt) (by rwa [mass_eq])
  rw [mass_eq, O_eq, ← hitShare_income] at p
  exact ⟨p, Credit.surplus b (hitShare_cap b) p⟩

#check pivot_paid
#check pivot_forced
#print axioms pivot_split
#print axioms pivot_excess
#print axioms pivot_paid
#print axioms pivot_forced
end Sample
end Gap287.G41.Bias
