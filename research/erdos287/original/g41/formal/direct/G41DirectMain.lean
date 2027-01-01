import G41PartnerRates
import G41Marks

/-! The direct main term and its conversion into the signed price.
Distinct labelled primes are weighted by the totient of their product.
The full unrestricted reciprocal measure is used only after the comparison. -/
noncomputable section
namespace Gap287.G41.DirectMain
open Finset Cells Price Partner LogSwap DirectTerms
open scoped Classical
set_option maxHeartbeats 2800000

def model (a : Main.Data) (v i j : ℕ) (r : Row) (y : List ℕ) : ℝ :=
  ∑ t ∈ (lists a.v y).filter List.Nodup,
    1/(Nat.totient t.prod:ℝ) * Partner.direct a v i j (plus r) (level a.v r y t)

def ticket (V : ℝ) (r : Row) (y t : List ℕ) : ℝ :=
  17*canonical.f (plus r) (17*level V r y t) + 0.00015

variable {a : Main.Data} {v i j : ℕ} {r : Row} {y : List ℕ} {V c : ℝ} {C : Curves}

theorem total (V : ℝ) (r : Row) (y : List ℕ) :
    (∑ t ∈ lists V y, 1/(t.prod:ℝ)*ticket V r y t) = DirectReturn.cell V r y := by
  unfold DirectReturn.cell charged unitMass LogSwap.value
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  rw [argument,ticket]
  ring

theorem distinct (bv : BV.Input) (h : PrimeMass.High V)
    (hr : r ∈ signedRows) (hy : y ∈ pieces r.bins) :
    (∑ t ∈ (lists V y).filter List.Nodup,
      1/(Nat.totient t.prod:ℝ)*ticket V r y t) ≤ DirectReturn.cell V r y + 1/10^24 := by
  have cost : ∀ t ∈ lists V y, |ticket V r y t| ≤ 100 := by
    intro t ht
    obtain ⟨_,l,u⟩ := DirectTerms.certified (zero_lt_one.trans_le h.vp) hr hy ht
    exact chargeSize _ l u
  have le := le_of_abs_le (Marks.compare h (PrimeMass.cumulative bv h) hr hy cost)
  rw [total] at le
  exact sub_le_iff_le_add'.mp le

theorem compare (bv : BV.Input) (h : PrimeMass.High a.v) (p : Budget a v i j C c)
    (hr : r ∈ signedRows) (hy : y ∈ pieces r.bins) :
    model a v i j r y ≤ (DirectReturn.cell a.v r y + 1/10^24)*a.d^2 := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (distinct bv h hr hy) (sq_nonneg _))
  rw [model,sum_mul]
  apply sum_le_sum
  intro t ht
  obtain ⟨_,l,u⟩ := DirectTerms.certified p.vp hr hy (mem_filter.mp ht).1
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (Partner.directPrice p _ l u) (by positivity)

def Discrepancy (a : Main.Data) (v i j : ℕ) : Prop :=
  ∀ r ∈ signedRows, ∀ y ∈ pieces r.bins,
    |sieve a v i j r y - model a v i j r y| ≤ 1/10^20*a.d^2

theorem settled (bv : BV.Input) (s : Setup.Genuine a.b v)
    (big : Family.threshold (Family.exponent 4083 4079) ≤ a.M)
    (hj : j ∈ a.test.labels) (p : Budget a v i j C c)
    (res : DirectReturn.Reserve a v i j) (err : Discrepancy a v i j) :
    Test.upper a.test a.v (a.unmarked {i,j}) i j Test.direct ≤
      (3.273362+0.00015*3.1+0.0000005)*a.d^2 := by
  apply DirectReturn.settled bv s big hj res
  intro r hr y hy
  have h : PrimeMass.High a.v := PrimeMass.base a.b big
  linarith only [le_of_abs_le (err r hr y hy),compare bv h p hr hy,sq_nonneg a.d]

#print axioms total
#print axioms distinct
#print axioms compare
#print axioms settled
end Gap287.G41.DirectMain
