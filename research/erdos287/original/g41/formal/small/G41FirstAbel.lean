import G41FirstCounts

/-! A finite Abel transformation controls all class differences.
We sum over moduli before spending the endpoint budgets. The
differences of the weights telescope, independently of the bin width. -/
noncomputable section
namespace Gap287.G41.Short
open Finset Real Marked
open scoped Classical
set_option maxHeartbeats 2200000

def firstBill (m n : ℕ) (E : ℕ → ℕ → ℝ) (q : ℕ) : ℝ :=
  2 * (firstWeight n * E n q + firstWeight (m+1) * E m q +
    ∑ i ∈ Ioc m (n-1), (firstWeight i - firstWeight (i+1)) * E i q)

variable {m n : ℕ} {E : ℕ → ℕ → ℝ}
variable (mp : 0 < (m:ℝ)) (ml : 1 ≤ log (m:ℝ))
include mp ml

private lemma weightFacts {i : ℕ} (mi : m ≤ i) :
    0 ≤ firstWeight i ∧ firstWeight i ≤ 1 ∧ firstWeight (i+1) ≤ firstWeight i := by
  have a : (m:ℝ) ≤ i := by exact_mod_cast mi
  have h := ml.trans (log_le_log mp a)
  have p := zero_lt_one.trans_le h
  exact ⟨div_nonneg zero_le_one p.le,
    (one_div_le_one_div_of_le zero_lt_one h).trans (by norm_num),
    one_div_le_one_div_of_le p (log_le_log (mp.trans_le a) (by simp))⟩

variable (lt : m < n)
include lt

theorem firstPair {q r s : ℕ} (rc : r.Coprime q) (sc : s.Coprime q)
    (ctl : ∀ i ∈ Icc m n, ∀ a : ℕ, a.Coprime q →
      |prior theta q a (i:ℝ) - (i:ℝ)/(q.totient:ℝ)| ≤ E i q) :
    |firstCount ((Ioc m n).filter Nat.Prime) q r -
      firstCount ((Ioc m n).filter Nat.Prime) q s| ≤ firstBill m n E q := by
  have h (i) (hi : i ∈ Icc m n) :
      |prior theta q r (i:ℝ) - prior theta q s (i:ℝ)| ≤ 2 * E i q := by
    rw [← sub_sub_sub_cancel_right _ _ ((i:ℝ)/(q.totient:ℝ)),two_mul]
    exact (abs_sub ..).trans (add_le_add (ctl i hi r rc) (ctl i hi s sc))
  have pos (i) (hi : i ∈ Icc m n) (j) (mj : m ≤ j) :
      |firstWeight j * prior theta q r (i:ℝ) - firstWeight j * prior theta q s (i:ℝ)| ≤
        2 * (firstWeight j * E i q) := by
    have p := (weightFacts mp ml mj).1
    rw [← mul_sub,abs_mul,abs_of_nonneg p,mul_left_comm 2]
    exact mul_le_mul_of_nonneg_left (h i hi) p
  rw [firstParts lt,firstParts lt,sub_sub_sub_comm,firstBill,mul_add]
  apply (abs_sub ..).trans
  apply add_le_add
  · rw [sub_sub_sub_comm,mul_add]
    exact (abs_sub ..).trans (add_le_add (pos n (mem_Icc.mpr ⟨lt.le,le_rfl⟩) n lt.le)
      (pos m (mem_Icc.mpr ⟨le_rfl,lt.le⟩) (m+1) (Nat.le_succ _)))
  rw [← sum_sub_distrib,mul_sum]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro i hi
  obtain ⟨mi,il⟩ := mem_Ioc.mp hi
  have d := (weightFacts mp ml mi.le).2.2
  rw [← mul_sub,abs_mul,abs_of_nonpos (sub_nonpos.mpr d),neg_sub,mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left (h i (mem_Icc.mpr ⟨mi.le,by omega⟩)) (sub_nonneg.mpr d)

omit mp ml lt in
private lemma firstSwap (m n : ℕ) (D : Finset ℕ) (w : ℕ → ℝ) (E : ℕ → ℕ → ℝ) :
    ∑ q ∈ D, w q * firstBill m n E q =
      2 * (firstWeight n * (∑ q ∈ D, w q * E n q) +
        firstWeight (m+1) * (∑ q ∈ D, w q * E m q) +
        ∑ i ∈ Ioc m (n-1), (firstWeight i - firstWeight (i+1)) *
          (∑ q ∈ D, w q * E i q)) := by
  have shift (i : ℕ) (a : ℝ) : ∑ q ∈ D, w q * (a * E i q) =
      a * (∑ q ∈ D, w q * E i q) := by
    rw [mul_sum]
    exact sum_congr rfl fun q _ => mul_left_comm _ _ _
  have dist (q : ℕ) : w q * firstBill m n E q =
      2 * (w q * (firstWeight n * E n q) + w q * (firstWeight (m+1) * E m q) +
        ∑ i ∈ Ioc m (n-1), w q * ((firstWeight i - firstWeight (i+1)) * E i q)) := by
    rw [firstBill,mul_left_comm (w q),mul_add (w q),mul_add (w q),mul_sum]
  simp_rw [dist]
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_comm (s := D) (t := Ioc m (n-1))]
  simp_rw [shift]

theorem firstPrice {D : Finset ℕ} {w : ℕ → ℝ} {A : ℝ} (ap : 0 ≤ A)
    (cost : ∀ i ∈ Icc m n, ∑ q ∈ D, w q * E i q ≤ A) :
    ∑ q ∈ D, w q * firstBill m n E q ≤ 4 * A := by
  have d (i) (hi : i ∈ Ioc m (n-1)) : 0 ≤ firstWeight i - firstWeight (i+1) :=
    sub_nonneg.mpr (weightFacts mp ml (mem_Ioc.mp hi).1.le).2.2
  have tel : ∑ i ∈ Ioc m (n-1), (firstWeight i - firstWeight (i+1)) =
      firstWeight (m+1) - firstWeight n := by
    have eq : Ioc m (n-1) = Ico (m+1) n := by
      ext i
      simp only [mem_Ioc,mem_Ico]
      omega
    rw [eq,sum_sub_distrib,← neg_sub,← sum_sub_distrib,sum_Ico_sub firstWeight lt,neg_sub]
  rw [firstSwap]
  calc
    _ ≤ 2 * (firstWeight n * A + firstWeight (m+1) * A +
        ∑ i ∈ Ioc m (n-1), (firstWeight i - firstWeight (i+1)) * A) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine add_le_add (add_le_add ?_ ?_) ?_
      · exact mul_le_mul_of_nonneg_left (cost n (mem_Icc.mpr ⟨lt.le,le_rfl⟩))
          (weightFacts mp ml lt.le).1
      · exact mul_le_mul_of_nonneg_left (cost m (mem_Icc.mpr ⟨le_rfl,lt.le⟩))
          (weightFacts mp ml (Nat.le_succ m)).1
      apply sum_le_sum
      intro i hi
      obtain ⟨mi,il⟩ := mem_Ioc.mp hi
      exact mul_le_mul_of_nonneg_left (cost i (mem_Icc.mpr ⟨mi.le,by omega⟩)) (d i hi)
    _ = 4 * (firstWeight (m+1) * A) := by rw [← sum_mul,tel];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left ap
      (weightFacts mp ml (Nat.le_succ m)).2.1) (by norm_num)

#print axioms firstBill
#print axioms firstPair
#print axioms firstPrice
end Gap287.G41.Short
