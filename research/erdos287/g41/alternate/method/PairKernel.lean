import Circle
import Mathlib.Tactic.IntervalCases

noncomputable section
namespace Gap287.G41.Pairs
open Moment Finset
open scoped Classical
set_option maxHeartbeats 4600000

def spike (g h : ℕ) : ℝ := if g = h then 1 else 0

def kernel (g h : ℕ) : ℝ :=
  (∑ r ∈ range 11, Arc.stencil (spike g) r * Arc.stencil (spike h) r) / 308

theorem diag {g : ℕ} (hg : g ∈ range 11) : kernel g g = 1 := by
  have up := mem_range.mp hg
  interval_cases g <;> norm_num [kernel,Arc.stencil,Arc.shift,spike,sum_range_succ]

theorem bound {g h : ℕ} (hg : g ∈ range 11) (hh : h ∈ range 11) :
    |kernel g h| ≤ 1 := by
  have a := diag hg
  have b := diag hh
  have c (σ : ℝ) (hs : σ^2 = 1) :
      0 ≤ kernel g g + 2 * σ * kernel g h + kernel h h := by
    unfold kernel
    rw [← mul_div_assoc, ← add_div, ← add_div, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    apply div_nonneg _ (by norm_num)
    refine sum_nonneg fun r _ => ?_
    let x := Arc.stencil (spike g) r
    let y := Arc.stencil (spike h) r
    change 0 ≤ x*x + 2*σ*(x*y) + y*y
    nlinarith only [sq_nonneg (x + σ*y),congrArg (fun z : ℝ => z*y^2) hs]
  rw [abs_le]
  constructor
  · linarith only [a,b,c 1 (by norm_num)]
  · linarith only [a,b,c (-1) (by norm_num)]

def atom (b : Sample) (u : ℕ → ℕ → ℝ) (n i j : ℕ) :=
  kernel (b.g i) (b.g j) * u i n * u j n

theorem linear (b : Sample) (u : ℕ → ℕ → ℝ) (n r : ℕ) :
    Arc.stencil (Arc.buckets b u n) r =
      ∑ i ∈ b.labels, Arc.stencil (spike (b.g i)) r * u i n := by
  unfold Arc.stencil Arc.buckets Arc.shift labelSet
  simp only [sum_filter, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [spike, sub_mul,add_mul,mul_assoc,ite_mul,one_mul,zero_mul]

theorem expand (b : Sample) (u : ℕ → ℕ → ℝ) (n : ℕ) :
    Arc.energy (Arc.buckets b u n) =
      ∑ i ∈ b.labels, ∑ j ∈ b.labels, atom b u n i j := by
  unfold Arc.energy
  simp only [linear,sq,sum_mul,mul_sum,div_eq_mul_inv]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  unfold atom kernel
  rw [div_eq_mul_inv,sum_mul,sum_mul,sum_mul]
  refine sum_congr rfl fun r _ => ?_
  ring

theorem distinct (b : Sample) (u : ℕ → ℕ → ℝ) (n : ℕ) :
    Arc.energy (Arc.buckets b u n) - (∑ i ∈ b.labels, (u i n)^2) =
      ∑ i ∈ b.labels, ∑ j ∈ b.labels.erase i, atom b u n i j := by
  rw [expand, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [← add_sum_erase _ _ hi, atom, diag (b.group i hi)]
  ring

#print axioms bound
#print axioms distinct
end Gap287.G41.Pairs
