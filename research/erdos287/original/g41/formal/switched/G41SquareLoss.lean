import G41SwitchPrice
import G41SelectionBound

/-! Nonsquarefree exceptions. The cutoff for a repeated prime is
strict and follows directly from the rough test. -/
noncomputable section
namespace Gap287.G41.Switched
open Finset Real
set_option maxHeartbeats 3200000

variable {V r : ℝ} {n : ℕ}

theorem squareWitness (vp : 0 < V) (lo : V ≤ log (n:ℝ)) (ok : passes V n)
    (bad : ¬Squarefree n) :
    ∃ p ∈ n.primeFactors, exp (V*4/68) < (p:ℝ) ∧ p^2 ∣ n := by
  rw [Nat.squarefree_iff_prime_squarefree] at bad
  push Not at bad
  obtain ⟨p,pp,h⟩ := bad
  have m := Nat.mem_primeFactors.mpr
    ⟨pp,(dvd_mul_right p p).trans h,(inputPositive vp lo).ne'⟩
  refine ⟨p,m,?_,by rwa [pow_two]⟩
  rw [← lt_log_iff_exp_lt (by exact_mod_cast pp.pos : (0:ℝ) < p)]
  linarith only [ok p m]

theorem crudePrice (vp : 0 < V) (lo : V ≤ log (n:ℝ))
    (hi : log (n:ℝ) ≤ (1+0.0000000001)*V) :
    Test.reverse V n ≤ (2:ℝ)^17 := by
  by_cases ok : passes V n
  · unfold passes at ok
    rw [Test.reverse,Test.rough,if_pos ok,one_mul,div_le_iff₀ (by norm_num),mul_comm]
    have b := crudeCorrection (Test.profile V n)
    have h : (2:ℤ)^(Test.profile V n).length ≤ 2^17 :=
      pow_le_pow_right₀ (by norm_num) (atMost vp lo hi ok)
    have k := b.trans (mul_le_mul_of_nonneg_left h (by norm_num))
    exact_mod_cast k
  · rw [rejected ok]
    positivity

def squarePrimes (V r : ℝ) : Finset ℕ :=
  (Icc 1 ⌊r⌋₊).filter fun p => p.Prime ∧ exp (V*4/68) < (p:ℝ) ∧ p^2 ≤ ⌊r⌋₊

def squarePrice (V r : ℝ) (n : ℕ) : ℝ :=
  (2:ℝ)^17 * ∑ p ∈ squarePrimes V r, if p^2 ∣ n then (1:ℝ) else 0

theorem squareNonneg (V r : ℝ) (n : ℕ) : 0 ≤ squarePrice V r n :=
  mul_nonneg (by positivity) (sum_nonneg (fun _ _ => by split <;> norm_num))

theorem repeated (vp : 0 < V) (lo : V ≤ log (n:ℝ))
    (hi : log (n:ℝ) ≤ (1+0.0000000001)*V) (top : (n:ℝ) ≤ r) (bad : ¬Squarefree n) :
    Test.reverse V n ≤ squarePrice V r n := by
  by_cases ok : passes V n
  · obtain ⟨p,m,h,d⟩ := squareWitness vp lo ok bad
    obtain ⟨pp,pd,_⟩ := Nat.mem_primeFactors.mp m
    have np := inputPositive vp lo
    have q : n ≤ ⌊r⌋₊ := Nat.le_floor top
    have w : p ∈ squarePrimes V r := mem_filter.mpr
      ⟨mem_Icc.mpr ⟨pp.one_le,(Nat.le_of_dvd np pd).trans q⟩,
        pp,h,(Nat.le_of_dvd np d).trans q⟩
    apply (crudePrice vp lo hi).trans
    apply le_mul_of_one_le_right (by positivity)
    have k := single_le_sum (f := fun p : ℕ => if p^2 ∣ n then (1:ℝ) else 0)
      (fun _ _ => by split <;> norm_num) w
    rwa [if_pos d] at k
  · rw [rejected ok]
    exact squareNonneg _ _ _

theorem pointwise (vp : 0 < V) (lo : V ≤ log (n:ℝ))
    (hi : log (n:ℝ) ≤ (1+0.0000000001)*V) (top : (n:ℝ) ≤ r) :
    Test.reverse V n ≤ labelled V n + squarePrice V r n := by
  by_cases sq : Squarefree n
  · exact (squarefree vp lo hi sq).trans (le_add_of_nonneg_right (squareNonneg _ _ _))
  · exact (repeated vp lo hi top sq).trans (le_add_of_nonneg_left (labelledNonneg _ _))

#print axioms squareWitness
#print axioms crudePrice
#print axioms squareNonneg
#print axioms repeated
#print axioms pointwise
end Gap287.G41.Switched
