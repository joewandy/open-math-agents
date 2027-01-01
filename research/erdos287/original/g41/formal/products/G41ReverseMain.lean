import G41PartnerRates
import G41ProductReturn
import G41PrimePowerCost

/-! Reversed comparison at the original upper and lower endpoints.
Retain labelled identical bins until the outer sum, then use exactly
the factorials of the switched test and the actual prime product mass. -/
noncomputable section
namespace Gap287.G41.ReverseMain
open Finset ProductReturn Switched Substitution Real
open scoped Classical
set_option maxHeartbeats 2600000

def left (a : Main.Data) (j : ℕ) := Setup.x a.b a.M j 2.997
def right (a : Main.Data) (j : ℕ) := Setup.x a.b a.M j 2.999
def density (a : Main.Data) (j : ℕ) := a.v/(right a j-left a j)
def square (a : Main.Data) (i j t : ℕ) := a.test.w * (a.unmarked {i,j} t)^2
def site (a : Main.Data) (v i j t : ℕ) :=
  square a i j t * Rosser.reverseWeight (Setup.Z a.b.k) v a.v (Rosser.hit (a.b.T i t))

def actual (a : Main.Data) (v i j : ℕ) (x : List ℕ) :=
  ∑ y ∈ hits a.v x (left a j) (right a j),
    ∑ t ∈ a.test.nodes with a.test.T j t = y.prod, site a v i j t

def model (a : Main.Data) (v i j : ℕ) (x : List ℕ) :=
  ((hits a.v x (left a j) (right a j)).card:ℝ) *
    (density a j * Partner.reverse a v i j)

def Discrepancy (a : Main.Data) (v i j : ℕ) : Prop :=
  ∀ x ∈ negativeSet, |actual a v i j x - model a v i j x| ≤ 1/10^20*a.d^2

variable {a : Main.Data} {b : Forms} {v i j M : ℕ} {C : Price.Curves} {c : ℝ}

theorem sample {y : List ℕ} (v : ℕ)
    (big : Family.threshold (Family.exponent 4083 4079) ≤ a.M)
    (hi : i ∈ a.test.labels) :
    (∑ n ∈ a.test.nodes with a.test.T j n = y.prod, primeBase a {i,j} i n) ≤
      (1+0.0000000001)*∑ n ∈ a.test.nodes with a.test.T j n = y.prod, site a v i j n := by
  rw [mul_sum]
  apply sum_le_sum
  intro n hn
  have m := (mem_filter.mp hn).1
  obtain ⟨l,u⟩ := sampleRange big hi m
  have vp := Length.logPower a.b big
  have le := Rosser.reversed (Setup.Z a.b.k) v vp l
  have sq : 0 ≤ square a i j n := mul_nonneg a.test.wp (sq_nonneg _)
  rw [site,mul_left_comm]
  change square a i j n * (if (a.b.T i n).Prime then log (a.b.T i n:ℝ)/a.v else 0)
      ≤ square a i j n * _
  apply mul_le_mul_of_nonneg_left _ sq
  apply le_trans _ (mul_le_mul_of_nonneg_left le (by norm_num : (0:ℝ) ≤ 1+0.0000000001))
  by_cases h : (a.b.T i n).Prime
  · rw [if_pos h,if_pos h,mul_one]
    exact (div_le_iff₀ vp).mpr u
  rw [if_neg h,if_neg h,mul_zero]

theorem switched (v : ℕ) (big : Family.threshold (Family.exponent 4083 4079) ≤ a.M)
    (hi : i ∈ a.test.labels) (j : ℕ) :
    products a.test.nodes (primeBase a {i,j} i) (a.test.T j)
      a.v (left a j) (right a j) ≤
      (1+0.0000000001)*∑ x ∈ negativeSet, weight x * actual a v i j x := by
  rw [products,mul_sum]
  apply sum_le_sum
  intro x _
  rw [mul_left_comm,actual]
  apply mul_le_mul_of_nonneg_left _ (weightNonneg _)
  rw [mul_sum]
  exact sum_le_sum fun y _ => sample (j:=j) (y:=y) v big hi

theorem sumPrice (err : Discrepancy a v i j) :
    (∑ x ∈ negativeSet, weight x * actual a v i j x) ≤
      density a j * bulk a.v (left a j) (right a j) * Partner.reverse a v i j +
        0.000000001*a.d^2 := by
  have cost : (∑ x ∈ negativeSet, weight x) ≤ 20000000000 :=
    le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun x _ _ => weightNonneg x)) weightTotal
  have r (x) (hx : x ∈ negativeSet) := mul_le_mul_of_nonneg_left
    (le_of_abs_le (err x hx)) (weightNonneg x)
  have h := sum_le_sum r
  simp only [model,mul_sub,sum_sub_distrib,← mul_assoc,← sum_mul] at h
  unfold bulk
  linarith only [h,mul_le_mul_of_nonneg_right cost (sq_nonneg a.d),sq_nonneg a.d]

theorem normalized (bv : BV.Input) (big : Family.threshold (Family.exponent 4083 4079) ≤ a.M)
    (hi : i ∈ a.test.labels) (hj : j ∈ a.test.labels) (p : Partner.Budget a v i j C c)
    (err : Discrepancy a v i j) :
    products a.test.nodes (primeBase a {i,j} i) (a.test.T j)
      a.v (left a j) (right a j) ≤
      (3.511*0.035254+0.00000049)*a.d^2 := by
  have rate : density a j * bulk a.v (left a j) (right a j) ≤ 0.0352540001 :=
    bulkActual a.b bv big hj
  have dp : 0 ≤ density a j :=
    div_nonneg p.vp.le (sub_nonneg.mpr (interval a.b big hj).lr.le)
  have bp : 0 ≤ bulk a.v (left a j) (right a j) :=
    sum_nonneg fun x _ => mul_nonneg (weightNonneg _) (Nat.cast_nonneg _)
  have cost := mul_le_mul_of_nonneg_left (Partner.reversePrice p) (mul_nonneg dp bp)
  have cap := mul_le_mul_of_nonneg_right rate (sq_nonneg a.d)
  exact (switched v big hi j).trans
    (by linarith only [sumPrice err,cost,cap,sq_nonneg a.d])

theorem settled (bv : BV.Input) (s : Setup.Genuine b v)
    (big : Family.threshold (Family.exponent 4083 4079) ≤ M)
    (hi : i ∈ range b.k) (hj : j ∈ range b.k)
    (p : Partner.Budget (Progression.data M s) v i j C c)
    (err : Discrepancy (Progression.data M s) v i j) :
    let a := Progression.data M s
    Test.upper a.test a.v (a.unmarked {i,j}) i j Test.reverse ≤
      (3.511*0.035254+0.0000005)*a.d^2 := by
  intro a
  have z := normalized bv big hi hj p err
  apply (actualPrimeSwitch s big hi hj).trans
  exact (add_le_add z le_rfl).trans (by rw [← add_mul];norm_num;exact le_rfl)

#print axioms sample
#print axioms switched
#print axioms sumPrice
#print axioms normalized
#print axioms settled
end Gap287.G41.ReverseMain
