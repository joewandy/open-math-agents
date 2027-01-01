import G41Rare

/-! A common endpoint just below the square root. The factor by which the
endpoint is reduced depends on the actual logarithm and is subpolynomial. -/
noncomputable section
namespace Gap287.G41.Large
open Real Finset
open scoped Classical ArithmeticFunction
set_option maxHeartbeats 3500000

def edge (x : ℝ) := ⌊exp (log x/2 - (log x)^(0.1:ℝ))⌋₊
def near (x : ℝ) := Icc 1 (edge x)

variable {k q : ℕ} {x V : ℝ}

theorem edgeData (h : Marked.Height k V) (xp : 0 < x) (lo : V ≤ log x) (hi : log x ≤ 2*V) :
    let Q := edge x
    let R := SBV.reserve V
    2 ≤ R ∧ R ≤ Q ∧ (Q:ℝ) ≤ x ∧ (Q:ℝ)^2*(R:ℝ)^2 ≤ x ∧
      (R:ℝ)^2 ≤ exp (0.058*V) ∧ (R:ℝ) ≤ exp (0.027*V) ∧
      (R:ℝ)^2*Short.pay V ≤ 100 := by
  intro Q R
  obtain ⟨p,le,_,u,v,w⟩ := SBV.parameters h xp lo hi
  have vp := zero_lt_one.trans_le h.vp
  have lx := vp.trans_le lo
  have h' : Marked.Height k (log x) :=
    ⟨h.kp,h.vp.trans lo,h.guard.trans_le (log_le_log vp lo)⟩
  have e : (Q:ℝ) ≤ exp (log x/2 - (log x)^(0.1:ℝ)) := Nat.floor_le (by positivity)
  have s : (R:ℝ) ≤ exp ((log x)^(0.1:ℝ)) := by
    refine (Nat.floor_le (exp_pos _).le).trans (exp_le_exp.mpr ?_)
    have t := rpow_le_rpow vp.le lo (by norm_num : (0:ℝ) ≤ 0.1)
    linarith only [t,rpow_pos_of_pos vp (0.1:ℝ)]
  refine ⟨p,le.trans ?_,e.trans ?_,?_,u,v,w⟩
  · apply Nat.floor_mono
    rw [rpow_def_of_pos xp,exp_le_exp]
    linarith only [h'.small,lx]
  · rw [← le_log_iff_exp_le xp]
    linarith only [lx,rpow_pos_of_pos lx (0.1:ℝ)]
  · apply (mul_le_mul (pow_le_pow_left₀ (by positivity) e 2)
      (pow_le_pow_left₀ (by positivity) s 2) (by positivity) (by positivity)).trans
    rw [sq,sq,← exp_add,← exp_add,← exp_add,← le_log_iff_exp_le xp]
    linarith


theorem primeEdge (bv : BV.Input) (h : Marked.Height k (log x)) (xp : 0 < x) :
    Short.Average k (near x) (fun n => Λ n) x x (Error.loss x) := by
  let V := log x
  let d := V^(0.1:ℝ)/V
  have vp := zero_lt_one.trans_le h.vp
  have h256 : exp 256 ≤ x := by
    rw [← le_log_iff_exp_le xp]
    nlinarith only [h.large,h.pay,h.small]
  have db : d ≤ 1/1000 := (div_le_iff₀ vp).mpr (by linarith only [h.small,vp])
  have dp : 0 < d := div_pos (rpow_pos_of_pos vp _) vp
  have vv : V*d = V^(0.1:ℝ) := mul_div_cancel₀ _ vp.ne'
  have v : 0 < V := vp
  have b : (edge x:ℝ) ≤ x^(1/2-d) := by
    rw [rpow_def_of_pos xp,show log x*(1/2-d) = log x/2 - (log x)^(0.1:ℝ) by
      change V*(1/2-d) = V/2 - V^(0.1:ℝ)
      linarith only [vv]]
    exact Nat.floor_le (exp_pos _).le
  let E (q : ℕ) := min (BV.sup x q) (2*V*x/(q.totient:ℝ))
  have xq : (edge x:ℝ) ≤ x := (edgeData h xp le_rfl (by linarith only [vp])).2.2.1
  have pp {q : ℕ} (hq : q ∈ near x) : 0 < q := (mem_Icc.mp hq).1
  have pos (q : ℕ) (hq : q ∈ near x) : 0 ≤ E q :=
    le_min ((abs_nonneg _).trans (BV.unit x (pp hq) (Nat.coprime_one_left q))) (by positivity)
  refine ⟨E,?_,?_⟩
  · intro q hq
    refine ⟨pos q hq,fun t ht => le_min (BV.unit x (pp hq) ht) ?_⟩
    exact discrepancy xp h.vp (lambdaLight xp h.vp) (pp hq)
      ((Nat.cast_le.mpr (mem_Icc.mp hq).2).trans xq) _
  refine SBV.uniformCost h xp le_rfl (by linarith only [vp]) xq E ?_ ?_
  · intro q hq
    refine ⟨pos q hq,(min_le_right ..).trans (div_le_div_of_nonneg_right ?_ (by positivity))⟩
    change 2*V*x ≤ 10^18*(2+2*V)*x
    linarith only [mul_nonneg v.le xp.le,xp]
  have raw := bv h256 dp db _ b
  refine (sum_le_sum fun q _ => min_le_left (BV.sup x q) _).trans (raw.trans ?_)
  have r : (SBV.reserve V:ℝ) ≤ exp (V^(0.1:ℝ)) := by
    refine (Nat.floor_le (exp_pos _).le).trans (exp_le_exp.mpr ?_)
    linarith only [rpow_pos_of_pos v (0.1:ℝ)]
  have rp : 0 < (SBV.reserve V:ℝ) := Nat.cast_pos.mpr
    ((show 0 < 2 by decide).trans_le (SBV.lowerReserve h).1)
  apply (le_div_iff₀ rp).mpr
  rw [mul_assoc _ (x ^ (1-d)) (SBV.reserve V:ℝ)]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · have e : (1+V)^8 ≤ (2+2*V)^24 :=
      (pow_le_pow_left₀ (by positivity) (show 1+V ≤ 2+2*V by linarith only [v]) _).trans
        (pow_le_pow_right₀ (by linarith only [v] : 1 ≤ 2+2*V) (by decide))
    exact mul_le_mul (by norm_num) e (by positivity) (by positivity)
  · apply (mul_le_mul_of_nonneg_left r (by positivity : 0 ≤ x^(1-d))).trans
    rw [rpow_def_of_pos xp,← exp_add,← le_log_iff_exp_le xp]
    change V*(1-d)+V^(0.1:ℝ) ≤ V
    linarith only [vv]


#print axioms edgeData
#print axioms primeEdge
end Gap287.G41.Large
