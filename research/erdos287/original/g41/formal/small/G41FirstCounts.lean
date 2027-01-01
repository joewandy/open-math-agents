import G41Small

/-! The reduced residue classes partition the primes of a bin once the
modulus is smaller than the first prime. A pairwise discrepancy bound
then controls the discrepancy from their actual mean. -/
noncomputable section
namespace Gap287.G41.Short
open Finset Real Marked
open scoped Classical
set_option maxHeartbeats 1400000

def firstCount (S : Finset ℕ) (q r : ℕ) : ℝ :=
  ((S.filter fun p => p ≡ r [MOD q]).card:ℝ)

theorem firstMean {S : Finset ℕ} {q r : ℕ} {e : ℝ} (qp : 0 < q)
    (cop : ∀ p ∈ S, p.Coprime q)
    (pair : ∀ a : ℕ, a.Coprime q → |firstCount S q r - firstCount S q a| ≤ e) :
    |firstCount S q r - (S.card:ℝ)/(q.totient:ℝ)| ≤ e := by
  let R := (range q).filter fun a => q.Coprime a
  have mp : (S : Set ℕ).MapsTo (fun p => p % q) R := by
    intro p hp
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt p qp),?_⟩
    exact ((ZMod.coprime_mod_iff_coprime p q).mpr (cop p hp)).symm
  have eq : ∑ a ∈ R, firstCount S q a = (S.card:ℝ) := by
    have h := card_eq_sum_card_fiberwise mp
    rw [h,Nat.cast_sum]
    apply sum_congr rfl
    intro a ha
    simp only [firstCount,Nat.ModEq,Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp ha).1)]
  have avg : |∑ a ∈ R, (firstCount S q r - firstCount S q a)| ≤ ∑ _a ∈ R, e :=
    (abs_sum_le_sum_abs ..).trans (sum_le_sum fun a ha => pair a (mem_filter.mp ha).2.symm)
  rw [sum_sub_distrib,eq,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at avg
  have tp : (0:ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr qp)
  apply (mul_le_mul_iff_right₀ tp).mp
  calc
    _ = |(q.totient:ℝ)*(firstCount S q r - (S.card:ℝ)/(q.totient:ℝ))| := by
      rw [abs_mul,abs_of_pos tp]
    _ ≤ _ := by rw [mul_sub,mul_div_cancel₀ _ tp.ne'];exact avg

def firstAtom (q r n : ℕ) : ℝ := if n ≡ r [MOD q] then theta n else 0
def firstWeight (n : ℕ) : ℝ := 1 / log (n:ℝ)

private lemma atomSum (q r n : ℕ) :
    ∑ i ∈ range (n+1), firstAtom q r i = prior theta q r (n:ℝ) := by
  rw [prior,classSet,Nat.floor_natCast,sum_filter,Nat.range_succ_eq_Icc_zero]
  unfold firstAtom
  symm
  apply sum_subset (Icc_subset_Icc (by decide : 0 ≤ 1) le_rfl)
  intro i hi ni
  simp only [mem_Icc] at hi ni
  have eq : i = 0 := by omega
  simp [eq,theta]

/-- Both endpoints enter with their own weight. The lower cutoff is
excluded, so the coefficient of the lower sum is evaluated one step later. -/
theorem firstParts {m n : ℕ} (lt : m < n) (q r : ℕ) :
    firstCount ((Ioc m n).filter Nat.Prime) q r =
      firstWeight n * prior theta q r (n:ℝ) -
      firstWeight (m+1) * prior theta q r (m:ℝ) -
      ∑ i ∈ Ioc m (n-1), (firstWeight (i+1) - firstWeight i) * prior theta q r (i:ℝ) := by
  have identity : firstCount ((Ioc m n).filter Nat.Prime) q r =
      ∑ i ∈ Ioc m n, firstWeight i * firstAtom q r i := by
    rw [firstCount,filter_filter,← sum_boole]
    apply sum_congr rfl
    intro i _
    by_cases p : i.Prime
    · have lp := Real.log_pos (show (1:ℝ) < i by exact_mod_cast p.one_lt)
      by_cases e : i ≡ r [MOD q] <;> simp [firstWeight,firstAtom,theta,p,e,lp.ne']
    · simp [firstAtom,theta,p]
  rw [identity]
  simpa only [smul_eq_mul,atomSum] using sum_Ioc_by_parts firstWeight (firstAtom q r) lt

#print axioms firstCount
#print axioms firstMean
#print axioms firstAtom
#print axioms firstWeight
#print axioms firstParts
end Gap287.G41.Short
