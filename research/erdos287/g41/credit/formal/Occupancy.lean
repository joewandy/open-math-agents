import G41Credit

/-! Exact optimisation over credit payments and a second-moment identity.
All counts are evaluated on the original sample, with the original weights. -/
noncomputable section
namespace Gap287.G41.Credit
open Finset Moment
open scoped Classical
set_option maxHeartbeats 3000000

variable (b : Sample)

def present (c : ℝ) : ℝ := if c = 0 then 0 else 1

def occupiedMass :=
  ∑ n ∈ b.nodes, short b n * ∑ j ∈ range 11, present (Moment.count b n j)

/-- Each prime hit earns an equal share of its group's unit budget.
Non-hits earn zero by the definition of earned. -/
def hitShare (i n : ℕ) : ℝ := 1 / Moment.count b n (b.g i)

theorem earned_hitShare (n j : ℕ) :
    earned b (hitShare b) n j = present (Moment.count b n j) := by
  calc
    _ = ∑ i ∈ labelSet b j, one b i n * (1 / Moment.count b n j) := by
      refine sum_congr rfl fun i hi => ?_
      rw [hitShare, (mem_filter.mp hi).2]
    _ = Moment.count b n j / Moment.count b n j := by
      rw [← sum_mul, ← Moment.count, one_div, div_eq_mul_inv]
    _ = _ := by
      by_cases h : Moment.count b n j = 0
      · simp [present, h]
      simp [present, h]

theorem hitShare_cap : Capacity b (hitShare b) := by
  intro n _ j _
  rw [earned_hitShare, present]
  split <;> norm_num

theorem hitShare_income : income b (hitShare b) = occupiedMass b := by
  simp only [income, occupiedMass, earned_hitShare]

theorem income_le {q : ℕ → ℕ → ℝ} (cap : Capacity b q) :
    income b q ≤ occupiedMass b := by
  refine sum_le_sum fun n hn => mul_le_mul_of_nonneg_left ?_ (mul_nonneg b.wp (sq_nonneg _))
  refine sum_le_sum fun j hj => ?_
  by_cases z : Moment.count b n j = 0
  · rw [empty b q z, present, if_pos z]
  rw [present, if_neg z]
  exact cap n hn j hj

/-- The maximum is attained even for an empty sample or zero weights. -/
theorem best : IsGreatest {y | ∃ q, Capacity b q ∧ income b q = y} (occupiedMass b) := by
  refine ⟨⟨hitShare b, hitShare_cap b, hitShare_income b⟩, ?_⟩
  rintro _ ⟨q, cap, rfl⟩
  exact income_le b cap

theorem wins_iff : Wins b ↔ 0.086 * primeMass b ≤ occupiedMass b := by
  constructor
  · rintro ⟨q,cap,low⟩
    exact low.trans (income_le b cap)
  exact fun low => ⟨hitShare b, hitShare_cap b, low.trans_eq (hitShare_income b).symm⟩

/-- J includes the diagonal. The defect term counts occupied groups only. -/
def J := ∑ n ∈ b.nodes, short b n * ∑ j ∈ range 11, (Moment.count b n j)^2

def defect (m : ℕ) (c : ℝ) : ℝ :=
  if c = 0 then 0 else (c - m) * (c - m - 1)

def D (m : ℕ) :=
  ∑ n ∈ b.nodes, short b n * ∑ j ∈ range 11, defect m (Moment.count b n j)

private theorem defect_nonneg (m c : ℕ) : 0 ≤ defect m (c : ℝ) := by
  unfold defect
  split
  · exact le_rfl
  rcases Nat.lt_or_ge m c with h | h
  · have h' : (m : ℝ) + 1 ≤ c := by exact_mod_cast Nat.succ_le_of_lt h
    exact mul_nonneg (by linarith only [h']) (by linarith only [h'])
  have h' : (c : ℝ) ≤ m := by exact_mod_cast h
  exact mul_nonneg_of_nonpos_of_nonpos (by linarith only [h']) (by linarith only [h'])

theorem D_nonneg (m : ℕ) : 0 ≤ D b m := by
  refine sum_nonneg fun n _ => mul_nonneg (mul_nonneg b.wp (sq_nonneg _)) ?_
  refine sum_nonneg fun j _ => ?_
  rw [countCard]
  exact defect_nonneg m _

private theorem point_identity (m : ℕ) (c : ℝ) :
    (m : ℝ)*(m+1)*present c = (2*(m : ℝ)+1)*c - c^2 + defect m c := by
  by_cases z : c = 0
  · simp [present, defect, z]
  simp only [present, defect, if_neg z]
  ring

theorem count_identity (m : ℕ) :
    (m : ℝ)*(m+1)*occupiedMass b = (2*(m : ℝ)+1)*primeMass b - J b + D b m := by
  have row (n : ℕ) :
      (m : ℝ)*(m+1)*(∑ j ∈ range 11, present (Moment.count b n j)) =
      (2*(m : ℝ)+1)*total b n - (∑ j ∈ range 11, (Moment.count b n j)^2) +
      ∑ j ∈ range 11, defect m (Moment.count b n j) := by
    rw [total, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => point_identity m (Moment.count b n j)
  unfold occupiedMass primeMass J D
  rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [mul_left_comm, row]
  ring

theorem wins_iff_corrected (m : ℕ) (hm : 1 ≤ m) :
    Wins b ↔ J b - D b m ≤ (2*(m : ℝ)+1 - 0.086*m*(m+1))*primeMass b := by
  have hp : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have pos : 0 < (m : ℝ)*(m+1) := by positivity
  rw [wins_iff, ← mul_le_mul_iff_right₀ pos, count_identity]
  constructor <;> intro h <;> linarith only [h]

theorem wins_iff_eleven : Wins b ↔ J b - D b 11 ≤ 11.648*primeMass b := by
  rw [wins_iff_corrected b 11 (by decide)]
  norm_num

theorem from_J (h : J b ≤ 14.475*primeMass b) :
    83/1200 * primeMass b ≤ income b (hitShare b) := by
  rw [hitShare_income]
  have eq := count_identity b 14
  norm_num at eq
  linarith only [eq, h, D_nonneg b 14]

theorem from_J_decimal (h : J b ≤ 14.475*primeMass b) :
    0.06916 * primeMass b ≤ income b (hitShare b) := by
  have nn : 0 ≤ primeMass b := by
    refine sum_nonneg fun n _ => mul_nonneg (mul_nonneg b.wp (sq_nonneg _)) ?_
    refine sum_nonneg fun j _ => ?_
    rw [countCard]
    positivity
  linarith only [from_J b h, nn]

#print axioms best
#print axioms wins_iff
#print axioms D_nonneg
#print axioms count_identity
#print axioms wins_iff_corrected
#print axioms wins_iff_eleven
#print axioms from_J
#print axioms from_J_decimal

end Gap287.G41.Credit
