import OddScale

/-!
The three fixed bands, the tested primes and the finite supply inputs.
The split into two collections uses the whole upper band and can be
chosen before any prime is tested.
-/

noncomputable section
namespace Gap287.G23.OddSupport

open Finset Real
open scoped Classical

def band (l u : ℝ) := (⌊u⌋₊).primesLE \ (⌊l⌋₊).primesLE

def rows (a : ℝ) := band (20*a) (30*a)

def columns (x : ℕ) (a : ℝ) := band (0.024*x/a) (0.030*x/a)

def top (x : ℕ) := band (0.91*x) x

def tests (n : ℕ) := band (0.9*n) n

structure Counts (x : ℕ) (a b : ℝ) : Prop where
  nrow : 8*a/b ≤ #(rows a)
  weight : 100000*b ≤ ∑ j ∈ columns x a, log (j:ℝ)
  ntop : 0.06*x/b ≤ #(top x)

variable {n x j : ℕ} {a b Z l u : ℝ}

theorem mem_band (lp : 0 ≤ l) (up : 0 ≤ u) :
    j ∈ band l u ↔ j.Prime ∧ l < (j:ℝ) ∧ (j:ℝ) ≤ u := by
  simp only [band, mem_sdiff, Nat.mem_primesLE, Nat.le_floor_iff lp, Nat.le_floor_iff up]
  grind

theorem mem_tests : j ∈ tests n ↔ j.Prime ∧ 0.9*(n:ℝ) < j ∧ j ≤ n := by
  simpa only [tests, Nat.cast_le] using
    (mem_band (j := j) (show 0 ≤ 0.9*(n:ℝ) by positivity) (Nat.cast_nonneg n))

theorem mem_top : j ∈ top x ↔ j.Prime ∧ 0.91*(x:ℝ) < j ∧ j ≤ x := by
  simpa only [top, Nat.cast_le] using
    (mem_band (j := j) (show 0 ≤ 0.91*(x:ℝ) by positivity) (Nat.cast_nonneg x))

theorem mem_rows (ap : 0 < a) :
    j ∈ rows a ↔ j.Prime ∧ 20*a < (j:ℝ) ∧ (j:ℝ) ≤ 30*a :=
  mem_band (by positivity) (by positivity)

theorem mem_columns (ap : 0 < a) :
    j ∈ columns x a ↔ j.Prime ∧ 0.024*x/a < (j:ℝ) ∧ (j:ℝ) ≤ 0.030*x/a :=
  mem_band (by positivity) (by positivity)

theorem Scale.xlarge (s : Scale n x a b Z) : 1000*a ≤ x := by
  linarith only [s.lower, mul_le_mul_of_nonneg_left s.large s.ap.le, s.ap]

theorem Scale.column_low (s : Scale n x a b Z) : 2400000*b ≤ 0.024*x/a := by
  rw [le_div_iff₀ s.ap]
  linarith only [s.lower]

theorem Scale.column_high (s : Scale n x a b Z) : 0.030*x/a ≤ 10000000*b := by
  rw [div_le_iff₀ s.ap]
  linarith only [s.upper, mul_pos s.ap s.bp]

theorem Scale.subsets (s : Scale n x a b Z) {m : ℕ} (enough : 4*a ≤ m) :
    (n:ℝ)^2 ≤ 2^m := by
  have := s.np
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow, log_pow, s.log_n]
  norm_num
  linarith only [enough, mul_le_mul_of_nonneg_left
    (show 0.5 ≤ log 2 by linarith [log_two_gt_d9]) (Nat.cast_nonneg (α := ℝ) m)]

theorem split_top (s : Scale n x a b Z) (counts : Counts x a b) :
    ∃ A B : Finset ℕ, Disjoint A B ∧ A ∪ B = top x ∧
      (n:ℝ)^2 ≤ 2^#A ∧ (n:ℝ)^2 ≤ 2^#B := by
  have big : 10*a ≤ #(top x) := by
    refine le_trans ?_ counts.ntop
    rw [le_div_iff₀ s.bp]
    linarith only [s.lower, mul_pos s.ap s.bp]
  obtain ⟨A,hA⟩ := powersetCard_nonempty.mpr (Nat.div_le_self (#(top x)) 2)
  obtain ⟨sub,half⟩ := mem_powersetCard.mp hA
  let B := top x \ A
  have cb : #B = #(top x) - #A := card_sdiff_of_subset sub
  have round : #(top x) ≤ 2*#A+1 := by omega
  have round' : (#(top x):ℝ) ≤ 2*#A+1 := by exact_mod_cast round
  have enough : 4*a ≤ #A := by linarith only [round',big,s.ba,s.large]
  refine ⟨A,B,disjoint_sdiff,union_sdiff_of_subset sub,s.subsets enough,s.subsets ?_⟩
  exact enough.trans (by exact_mod_cast (show #A ≤ #B by omega))

#print axioms mem_band
#print axioms mem_tests
#print axioms mem_top
#print axioms mem_rows
#print axioms mem_columns
#print axioms Scale.xlarge
#print axioms Scale.column_low
#print axioms Scale.column_high
#print axioms Scale.subsets
#print axioms split_top
end Gap287.G23.OddSupport
end
