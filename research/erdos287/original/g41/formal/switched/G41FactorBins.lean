import G41Price
import G41MassChange
import Mathlib.Data.Nat.Squarefree

/-! Sum and sort the actual logarithmic bin indices. For the upper
constraint one may replace the product of distinct primes by the input.
The lower constraint uses equality of the product for squarefree inputs. -/
noncomputable section
namespace Gap287.G41.Switched
open Finset Real Reverse
open scoped ENNReal
set_option maxHeartbeats 3200000

variable {V : ℝ} {n p : ℕ}

/-- The strict cutoff used by the arithmetic test. -/
def passes (V : ℝ) (n : ℕ) : Prop :=
  ∀ p ∈ n.primeFactors, V*4 < 68*log (p:ℝ)

theorem inputPositive (vp : 0 < V) (lo : V ≤ log (n:ℝ)) : 0 < n := by
  by_contra! b
  rw [show n = 0 by omega] at lo
  norm_num at lo
  linarith

theorem radical (sq : Squarefree n) : n.primeFactors.toList.prod = n := by
  simpa using Nat.prod_primeFactors_of_squarefree sq

private lemma scaled (vp : 0 < V) (pp : p.Prime) :
    0 ≤ 68*log (p:ℝ)/V :=
  div_nonneg (mul_nonneg (by norm_num) (log_nonneg (by exact_mod_cast pp.one_le))) vp.le

theorem physical (vp : 0 < V) (pp : p.Prime) :
    (p:ℝ) ∈ physicalBin V (Test.bin V p) := by
  have a := Nat.floor_le (scaled vp pp)
  have b := Nat.lt_floor_add_one (68*log (p:ℝ)/V)
  rw [physicalIff vp (by exact_mod_cast pp.pos),exponentBin,Set.mem_Ico,Test.bin]
  rw [mul_div_assoc] at a b ⊢
  constructor <;> linarith

theorem roughBins (vp : 0 < V) (ok : passes V n) : good (Test.profile V n) := by
  intro i hi
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hi
  apply Nat.le_floor
  rw [le_div_iff₀ vp]
  push_cast
  linarith only [ok p (mem_toList.mp hp)]

theorem sumBins (vp : 0 < V) (lo : V ≤ log (n:ℝ)) (hi : log (n:ℝ) ≤ (1+0.0000000001)*V) :
    (Test.profile V n).sum ≤ 68 ∧
      (Squarefree n → 68 < (Test.profile V n).sum + (Test.profile V n).length) := by
  have pp (p : ℕ) (h : p ∈ n.primeFactors) := (Nat.mem_primeFactors.mp h).1
  have np := inputPositive vp lo
  have rp : 0 < ∏ p ∈ n.primeFactors, p := prod_pos (fun p h => (pp p h).pos)
  have rd := Nat.le_of_dvd np (Nat.prod_primeFactors_dvd n)
  have total : (∑ p ∈ n.primeFactors, 68*log (p:ℝ)/V) =
      68*log ((∏ p ∈ n.primeFactors, p : ℕ):ℝ)/V := by
    rw [← Finset.sum_div,← Finset.mul_sum,Nat.cast_prod,
      log_prod (fun p h => (Nat.cast_pos.mpr (pp p h).pos).ne')]
  have sumEq : (Test.profile V n).sum = ∑ p ∈ n.primeFactors, Test.bin V p := by
    simp [Test.profile]
  rw [sumEq]
  constructor
  · have m := log_le_log (show (0:ℝ) < ((∏ p ∈ n.primeFactors, p : ℕ):ℝ)
       by exact_mod_cast rp) (show ((∏ p ∈ n.primeFactors, p : ℕ):ℝ) ≤ (n:ℝ)
       by exact_mod_cast rd)
    have h : (((∑ p ∈ n.primeFactors, Test.bin V p):ℕ):ℝ) < 69 := by
      rw [Nat.cast_sum]
      apply lt_of_le_of_lt (sum_le_sum (fun p hp => Nat.floor_le (scaled vp (pp p hp))))
      rw [total,div_lt_iff₀ vp]
      linarith
    have : (∑ p ∈ n.primeFactors, Test.bin V p) < 69 := by exact_mod_cast h
    omega
  · intro sq
    have r := Nat.prod_primeFactors_of_squarefree sq
    have m : n.primeFactors.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty.mp h,prod_empty] at r
      rw [← r] at lo
      norm_num at lo
      linarith
    have k : (∑ p ∈ n.primeFactors, 68*log (p:ℝ)/V) <
        ∑ p ∈ n.primeFactors, ((Test.bin V p:ℝ)+1) :=
      sum_lt_sum_of_nonempty m (fun p _ => Nat.lt_floor_add_one _)
    rw [total,r,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at k
    have h : (68:ℝ) < (∑ p ∈ n.primeFactors, (Test.bin V p:ℝ)) + n.primeFactors.card := by
      apply lt_of_le_of_lt _ k
      rw [le_div_iff₀ vp]
      linarith
    rw [Test.profile,List.length_map,length_toList]
    exact_mod_cast h

theorem atMost (vp : 0 < V) (lo : V ≤ log (n:ℝ)) (hi : log (n:ℝ) ≤ (1+0.0000000001)*V)
    (ok : passes V n) : (Test.profile V n).length ≤ 17 := by
  have h := Cells.lowerSum (roughBins vp ok)
  have k := (sumBins vp lo hi).1
  omega

theorem scorePerm {x y : List ℕ} (p : x.Perm y) : Cells.score x = Cells.score y :=
  valuePerm Cells.table p

def negativeSet := profiles.toFinset.filter fun x => Cells.score x < 0

theorem selectProfile (vp : 0 < V) (lo : V ≤ log (n:ℝ)) (hi : log (n:ℝ) ≤ (1+0.0000000001)*V)
    (ok : passes V n) (sq : Squarefree n) (neg : Cells.score (Test.profile V n) < 0) :
    ∃ x ∈ negativeSet, (Test.profile V n).Perm x := by
  obtain ⟨x,p,ord⟩ := sortedRep (Test.profile V n)
  obtain ⟨a,b⟩ := sumBins vp lo hi
  have u := b sq
  have l : 2 ≤ x.length := by
    rw [p.sum_eq,p.length_eq] at u
    rw [scorePerm p] at neg
    cases x with
    | nil => simp at u
    | cons i y =>
      cases y with
      | nil =>
        simp only [List.length_singleton,List.sum_singleton] at u
        rw [(Cells.primeScore (show 17 ≤ i by omega)).1] at neg
        omega
      | cons => simp
  refine ⟨x,mem_filter.mpr ⟨List.mem_toFinset.mpr (fullRange.mpr ?_),by rwa [← scorePerm p]⟩,p⟩
  exact ⟨ord,goodPerm p (roughBins vp ok),l,by rwa [← p.sum_eq],
    by rwa [← p.sum_eq,← p.length_eq]⟩

#print axioms inputPositive
#print axioms radical
#print axioms physical
#print axioms roughBins
#print axioms sumBins
#print axioms atMost
#print axioms scorePerm
#print axioms selectProfile
end Gap287.G41.Switched
