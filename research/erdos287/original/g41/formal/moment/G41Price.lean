import G41Moment
import G41Profiles
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-! A signed price comparison on the original sample. Every prime
occurrence in the table has a label, even in repeated bins. -/
noncomputable section
namespace Gap287.G41.Test
open Finset Moment Real
open scoped Classical ArithmeticFunction
set_option maxHeartbeats 1600000

def bin (V : ℝ) (p : ℕ) := ⌊68*log (p:ℝ)/V⌋₊
def profile (V : ℝ) (n : ℕ) := n.primeFactors.toList.map (bin V)
def rough (V : ℝ) (n : ℕ) : ℝ :=
  if ∀ p ∈ n.primeFactors, V*4 < 68*log (p:ℝ) then 1 else 0

/-- The corrected test counts subsets of distinct prime divisors even
at nonsquarefree inputs. This convention requires a correction there. -/
def direct (V : ℝ) (n : ℕ) : ℝ :=
  rough V n * (Cells.score (profile V n):ℝ)/100000000
def reverse (V : ℝ) (n : ℕ) : ℝ :=
  rough V n * (Cells.correction (profile V n):ℝ)/100000000

theorem roughPos (V : ℝ) (n : ℕ) : 0 ≤ rough V n := by
  unfold rough
  split <;> norm_num

theorem positive (V : ℝ) (n : ℕ) : 0 ≤ direct V n + reverse V n := by
  rw [direct,reverse,← add_div,← mul_add,← Int.cast_add]
  exact div_nonneg (mul_nonneg (roughPos V n) (by exact_mod_cast Cells.corrected _)) (by norm_num)

theorem onPrime {V : ℝ} {p : ℕ} (h : p.Prime) (vp : 0 < V) (big : V ≤ log (p:ℝ)) :
    direct V p = 1 ∧ reverse V p = 0 := by
  have h1 : 17 ≤ bin V p := by
    apply Nat.le_floor
    rw [le_div_iff₀ vp]
    push_cast; linarith
  have h2 : rough V p = 1 := by
    simp only [rough,h.primeFactors,mem_singleton,forall_eq]
    rw [if_pos (by linarith)]
  have h3 : profile V p = [bin V p] := by simp [profile,h.primeFactors]
  rw [direct,reverse,h2,h3,(Cells.primeScore h1).1,(Cells.primeScore h1).2]
  norm_num

variable (b : Sample) (V : ℝ) (P : ℕ → ℝ) (i j : ℕ)
def base (n : ℕ) : ℝ := b.w * P n ^ 2 * (Λ (b.T i n) / V)
def upper (f : ℝ → ℕ → ℝ) : ℝ := ∑ n ∈ b.nodes, base b V P i n * f V (b.T j n)

theorem cover (vp : 0 < V) (large : ∀ k ∈ b.labels, ∀ n ∈ b.nodes,
      V ≤ log (b.T k n:ℝ))
    (hi : i ∈ b.labels) (hj : j ∈ b.labels)
    (agree : ∀ n ∈ b.nodes, (b.T i n).Prime → (b.T j n).Prime → b.P n = P n) :
    price b i j ≤ upper b V P i j direct + upper b V P i j reverse := by
  unfold price upper
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro n hn
  rw [← mul_add]
  have h : 0 ≤ base b V P i n * (direct V (b.T j n) + reverse V (b.T j n)) :=
    mul_nonneg (mul_nonneg (mul_nonneg b.wp (sq_nonneg _))
      (div_nonneg ArithmeticFunction.vonMangoldt_nonneg vp.le)) (positive _ _)
  by_cases a : (b.T i n).Prime
  · by_cases c : (b.T j n).Prime
    · obtain ⟨s,t⟩ := onPrime c vp (large j hj n hn)
      rw [s,t,add_zero,mul_one,short,base,agree n hn a c,one,one,if_pos a,if_pos c,
        mul_one,mul_one,ArithmeticFunction.vonMangoldt_apply_prime a]
      exact le_mul_of_one_le_right (mul_nonneg b.wp (sq_nonneg _))
        ((one_le_div vp).mpr (large i hi n hn))
    · simpa only [one,if_neg c,mul_zero] using h
  · simpa only [one,if_neg a,mul_zero,zero_mul] using h

/-- Quantities are measured in the units of (15), before adding the
errors. The errors include repeated factors in the correction. -/
structure Prices where
  μ : ℝ
  ν : ℝ
  vol : ℝ
  err₁ : ℝ
  err₂ : ℝ
  directBound : μ ≤ 3.273362
  reverseBound : ν ≤ 0.035254
  volume : vol ≤ 3.1
  errors : err₁ + err₂ ≤ 0.000001

theorem charge (p : Prices) :
    p.μ + 0.00015*p.vol + p.err₁ + (3.511*p.ν + p.err₂) ≤ 3.398 := by
  linarith only [p.directBound,p.reverseBound,p.volume,p.errors]

theorem reversedRate :
    ((2:ℝ)/0.56986 + 0.00015) * (1+10^(-9:ℤ)) < 3.511 := by norm_num

theorem paid (p : Prices) {d : ℝ}
    (a : upper b V P i j direct ≤ (p.μ+0.00015*p.vol+p.err₁)*d^2)
    (c : upper b V P i j reverse ≤ (3.511*p.ν+p.err₂)*d^2)
    (vp : 0 < V) (large : ∀ k ∈ b.labels, ∀ n ∈ b.nodes, V ≤ log (b.T k n:ℝ))
    (hi : i ∈ b.labels) (hj : j ∈ b.labels)
    (agree : ∀ n ∈ b.nodes, (b.T i n).Prime → (b.T j n).Prime → b.P n = P n) :
    price b i j ≤ 3.398*d^2 := by
  apply le_trans (cover b V P i j vp large hi hj agree)
  apply le_trans (add_le_add a c)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (charge p) (sq_nonneg _)

#print axioms roughPos
#print axioms positive
#print axioms onPrime
#print axioms cover
#print axioms charge
#print axioms reversedRate
#print axioms paid
end Gap287.G41.Test
