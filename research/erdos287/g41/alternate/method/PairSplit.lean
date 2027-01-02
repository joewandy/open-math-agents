import Bridge
import PairKernel

/- The three estimates below remain separate analytic inputs.
"central" includes all mixed terms with fewer than 140 factors on each side. -/
noncomputable section
namespace Gap287.G41.Pairs
open Moment Grouped Finset
open scoped Classical
set_option maxHeartbeats 2600000

def four (v : ℝ) (t : ℕ) : Prop :=
  t.primeFactors.card = 4 ∧ ∃ p ∈ t.primeFactors, 0.462*v ≤ Real.log (p:ℝ)

def longFour (v : ℝ) (t u : ℕ) : Prop := four v t ∧ four v u

def many (_ : ℝ) (t u : ℕ) : Prop :=
  140 ≤ max t.primeFactors.card u.primeFactors.card

def central (v : ℝ) (t u : ℕ) : Prop :=
  max t.primeFactors.card u.primeFactors.card < 140 ∧ ¬ longFour v t u

def weight (a : Main.Data) (n i j : ℕ) :=
  atom a.test (fun i n => totalScore a remainder n i) n i j

def part (a : Main.Data) (reg : ℝ → ℕ → ℕ → Prop) :=
  ∑ n ∈ a.test.nodes, short a.test n * ∑ i ∈ a.test.labels, ∑ j ∈ a.test.labels.erase i,
    if reg a.v (a.b.T i n) (a.b.T j n) then weight a n i j else 0

theorem partition (a : Main.Data) :
    off a remainder = part a longFour + part a many + part a central := by
  unfold off Grouped.diagonal part
  simp only [← sum_sub_distrib, ← sum_add_distrib, ← mul_add, ← mul_sub]
  refine sum_congr rfl fun n _ => ?_
  congr 1
  rw [groups,distinct]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold weight
  by_cases h : longFour a.v (a.b.T i n) (a.b.T j n)
  · have less : ¬many a.v (a.b.T i n) (a.b.T j n) := by
      unfold many
      rw [h.1.1,h.2.1]
      decide
    simp [central,h,less]
  · by_cases u : many a.v (a.b.T i n) (a.b.T j n)
    · have c : ¬ central a.v (a.b.T i n) (a.b.T j n) := fun v => (not_lt.mpr u) v.1
      simp [h,u,c]
    · have c : central a.v (a.b.T i n) (a.b.T j n) := ⟨lt_of_not_ge u,h⟩
      simp [h,u,c]

structure Arithmetic (a : Main.Data) : Prop where
  prepared : Transfer a
  four : part a longFour ≤ 0.354 * Moment.rate a.test a.d
  manyBound : part a many ≤ 0.001 * Moment.rate a.test a.d

def Target (a : Main.Data) : Prop :=
  part a central ≤ 0.325 * Moment.rate a.test a.d

theorem combine (a : Main.Data) (p : Arithmetic a) (goal : Target a) :
    Works a := by
  refine ⟨p.prepared, ?_⟩
  unfold Joint
  rw [partition]
  unfold Target at goal
  linarith only [p.four,p.manyBound,goal]

#print axioms partition
#print axioms combine
end Gap287.G41.Pairs
