import G41DirectTerms
import G41LogSwap
import G41Reciprocal

/-! A discrete upper price for the direct half. The assumption on
an individual row and cell is before the sum of signed prices. -/
noncomputable section
namespace Gap287.G41.DirectReturn
open Real Finset Cells DirectTerms Price LogSwap PrimeMass
open scoped Classical
set_option maxHeartbeats 2600000

variable {a : Main.Data} {v i j : ℕ} {V : ℝ}

def cell (V : ℝ) (row : Row) (y : List ℕ) :=
  17*LogSwap.charged V row y + 0.00015*unitMass V row y

theorem tiny (v : High V) : 0 ≤ 5*δ V ∧ 5*δ V ≤ 1/10^25 := by
  have high := v.guard.trans_le (log_le_self (zero_le_one.trans v.vp))
  have vp := zero_lt_one.trans_le v.vp
  have pow : (200000000:ℝ)^4 ≤ V^100 :=
    (pow_le_pow_left₀ (by norm_num) high.le 4).trans
      (pow_le_pow_right₀ v.vp (by decide))
  rw [δ]
  refine ⟨by positivity,?_⟩
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [pow]

theorem primePrices (bv : BV.Input) (v : High V) :
    signedTotal V ≤ 3.2733620001 ∧ volumeTotal V ≤ 3.1 := by
  obtain ⟨l,u⟩ := tiny v
  obtain ⟨a,b⟩ := prices (zero_lt_one.trans_le v.vp) (cumulative bv v) l (u.trans (by norm_num))
  constructor <;> linarith only [a,b,u]

theorem totalAdd (f g : Row → List ℕ → ℝ) (w : ℝ) :
    LogSwap.total (fun row y => f row y + w * g row y) =
    LogSwap.total f + w * LogSwap.total g := by
  unfold LogSwap.total
  simp only [sumAdd,sumLeft,mul_add,← mul_assoc]
  rw [← sumLeft]
  congr 1
  apply sumCongr
  intro row _
  ring

theorem totalRight (f : Row → List ℕ → ℝ) (w : ℝ) :
    LogSwap.total (fun row y => f row y * w) = LogSwap.total f * w := by
  unfold LogSwap.total
  simp only [sumMul,← mul_assoc]

theorem combined (V : ℝ) : LogSwap.total (cell V) =
    signedTotal V + 0.00015 * volumeTotal V := by
  rw [show cell V = fun r y => 17*LogSwap.charged V r y + 0.00015*unitMass V r y by rfl,
    totalAdd]
  congr 1
  unfold LogSwap.total signedTotal
  apply sumCongr
  intro row _
  rw [sumLeft]
  ring

def Reserve (a : Main.Data) (v i j : ℕ) : Prop :=
  LogSwap.total (reserve a v i j) ≤ 0.0000001*a.d^2

theorem plain (a : Main.Data) (i j : ℕ) : Reserve a 1 i j := by
  have e : reserve a 1 i j = fun _ _ => 0 := funext fun _ => funext fun _ =>
    noneReserved a i j _ _
  rw [Reserve,e]
  have h := totalRight (fun _ _ => 1) 0
  simp only [mul_zero] at h
  rw [h]
  positivity

theorem settled (bv : BV.Input) (s : Setup.Genuine a.b v)
    (big : Family.threshold (Family.exponent 4083 4079) ≤ a.M)
    (hj : j ∈ a.test.labels) (res : Reserve a v i j)
    (pay : ∀ row ∈ signedRows, ∀ y ∈ pieces row.bins,
      sieve a v i j row y ≤ cell a.v row y * a.d^2 + 1/10^19*a.d^2) :
    Test.upper a.test a.v (a.unmarked {i,j}) i j Test.direct ≤
      (3.273362+0.00015*3.1+0.0000005)*a.d^2 := by
  have vp : 0 < a.v := Length.logPower a.b big
  have high : High a.v := base a.b big
  obtain ⟨l,u⟩ := primePrices bv high
  have b := aggregateTight (f := Draws.weighted a.test a.v (a.unmarked {i,j}) i j)
    (g := fun row y => cell a.v row y * a.d^2 + 1 * reserve a v i j row y)
    (C := 1/10^19*a.d^2) (by positivity) (by
      intro row hr y hy
      rw [one_mul,add_right_comm]
      exact (bound s big hj i hy).trans (add_le_add (pay row hr y hy) le_rfl))
  rw [Draws.direct _ _ _ _ _ vp]
  refine b.trans ?_
  rw [totalAdd (fun row y => cell a.v row y * a.d^2) _ 1,one_mul,
    totalRight,combined]
  unfold Reserve at res
  linarith only [res,mul_le_mul_of_nonneg_right l (sq_nonneg a.d),
    mul_le_mul_of_nonneg_right u (sq_nonneg a.d),sq_nonneg a.d]

#print axioms tiny
#print axioms primePrices
#print axioms totalAdd
#print axioms totalRight
#print axioms combined
#print axioms plain
#print axioms settled
end Gap287.G41.DirectReturn
