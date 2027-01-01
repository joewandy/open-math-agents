import G41PanelScalar
import G41DoubleDyads

noncomputable section G41DetectBins

/-! Work at the original dyadic lengths of the two selected
products. Stripping may move the logarithmic centre but preserves
the factor-two comparison inside each side of a fixed panel. -/
namespace Gap287.G41.Detector.Sheet
open Double Double.Rates Invoice Chart Finset Real
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

variable {k n l m d : ℕ} {X a b : ℝ} {o : Bars (log X)}
    (t : Invoice.Scale k X)

def budget (o : Bars (log X)) :=
  exp (o.a+o.b-Bars.margin (log X))

def Dyadic (a : ℝ) (n : ℕ) := exp a ≤ n ∧ (n:ℝ) ≤ 2*exp a

theorem Dyadic.narrow (h : Dyadic a n) (z : Dyadic a l)
    (p : 0 < d) (c : d ∣ n) (w : d ∣ l) : n/d ≤ 2*(l/d) := by
  apply Nat.le_of_mul_le_mul_left _ p
  rw [Nat.mul_div_cancel' c,mul_left_comm,Nat.mul_div_cancel' w]
  exact_mod_cast h.2.trans (mul_le_mul_of_nonneg_left z.1 (by norm_num : (0:ℝ) ≤ 2))

include t in
theorem tolerance_log :
    log (discard (log X)) ≤ log X/10^24 ∧ log (Rates.weights (log X)) ≤ log X/10^24 ∧
      (discard (log X):ℝ) ≤ small X ∧ Rates.weights (log X) ≤ small X := by
  obtain ⟨w,_,d,_⟩ := logarithms (horizon t)
  have p : (0:ℝ) < discard (log X) := Nat.cast_pos.mpr (Rates.divisorPos (horizon t))
  refine ⟨d,w,?_,?_⟩
  · rw [← Real.log_le_log_iff p t.sp,t.log_small]
    unfold eta
    linarith only [d,t.huge]
  rw [← Real.log_le_log_iff (show 0 < Rates.weights (log X) from exp_pos _) t.sp,t.log_small]
  unfold eta
  linarith only [w,t.huge]

/-- The short and complementary pieces may be much closer to
their nominal lengths than the final price requires. Retain this
precision for the ratio of the two smooth axes. -/
def slop (v : ℝ) := v / 10^18

include t in
theorem near (h : Dyadic a n) (p : d ∈ Icc 1 (discard (log X))) (e : n = d*l) :
    |log l-a| ≤ slop (log X) := by
  obtain ⟨u,v⟩ := mem_Icc.mp p
  have dp : (0:ℝ) < d := Nat.cast_pos.mpr u
  obtain ⟨h₁,h₂⟩ := h
  have rp := (exp_pos _).trans_le h₁
  have lp : (0:ℝ) < l := Nat.cast_pos.mpr (Nat.pos_of_mul_pos_left
    (show 0 < d*l by rw [← e]; exact Nat.cast_pos.mp rp))
  have z₁ := Real.log_le_log (exp_pos _) h₁
  have z₂ := Real.log_le_log rp h₂
  have q₁ := Real.log_nonneg (show (1:ℝ) ≤ d by exact_mod_cast u)
  have q₂ := (Real.log_le_log dp (Nat.cast_le.mpr v)).trans (tolerance_log t).1
  rw [e,Nat.cast_mul,Real.log_mul dp.ne' lp.ne',Real.log_exp] at z₁
  rw [e,Nat.cast_mul,Real.log_mul dp.ne' lp.ne',
    Real.log_mul (by norm_num) (exp_pos _).ne',Real.log_exp] at z₂
  rw [abs_le,slop]
  constructor <;> linarith only [z₁,z₂,q₁,q₂,t.huge,Real.log_two_lt_d9]

include t in
theorem product_limit (p : 0 < l) (q : 0 < m)
    (u : |log l-o.a| ≤ gap (log X)) (v : |log m-o.b| ≤ gap (log X)) :
    exp (o.a+o.b-2*gap (log X)) ≤ ((l*m:ℕ):ℝ) ∧ ((l*m:ℕ):ℝ) ≤ X^8 := by
  have y : (0:ℝ) < l := Nat.cast_pos.mpr p
  have z : (0:ℝ) < m := Nat.cast_pos.mpr q
  have r := mul_pos y z
  have x := zero_lt_one.trans_le t.x
  rw [Nat.cast_mul,← Real.log_le_log_iff (exp_pos _) r,← Real.log_le_log_iff r (pow_pos x _),
    Real.log_exp,Real.log_mul y.ne' z.ne',Real.log_pow]
  push_cast
  rw [abs_le,gap] at u v
  unfold gap
  exact ⟨by linarith,by linarith only [u,v,o.sum,t.huge]⟩

include t in
theorem coefficient_limit :
    (small X)^2 * (small X)^2 / exp (o.a+o.b-2*gap (log X)) * budget o ≤
      small X/2 := by
  have p := t.sp
  unfold budget
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  simp (disch := positivity) only [Real.log_div,Real.log_mul,Real.log_pow,Real.log_exp,t.log_small]
  push_cast
  unfold gap Bars.margin eta
  linarith only [Real.log_two_lt_d9,t.huge]

include t in
theorem axis_compare {C D : ℝ} (p : 0 < C) (q : 0 < D) (h : 0 < l)
    (a : |log l-o.a| ≤ slop (log X))
    (u : |log C-(o.NR-o.b)| ≤ slop (log X))
    (v : |log D-(o.NR-o.a)| ≤ slop (log X)) :
    2*C ≤ small X * l * D := by
  have y := t.sp
  have w : (0:ℝ) < l := Nat.cast_pos.mpr h
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  simp (disch := positivity) only [Real.log_mul,t.log_small]
  rw [abs_le,slop] at u v a
  unfold eta
  linarith only [a,u,v,o.short,t.huge,Real.log_two_lt_d9]

include t in
theorem square_count :
    (Fintype.card (Dyads.Bins (bits (log X))):ℝ) ≤ small X^2 := by
  rw [Dyads.bins,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  apply pow_le_pow_left₀ (by positivity)
  have h := t.huge
  have z : 0 ≤ 20*log X := by linarith
  have q : (bits (log X):ℝ) < 20*log X+1 := Nat.ceil_lt_add_one z
  linarith only [q,t.logCost,t.huge]

include t in
theorem code_count (m₁ m₂ : ℕ)
    (c : (m₁:ℝ) ≤ Rates.weights (log X)) (f : (m₂:ℝ) ≤ Rates.weights (log X)) :
    2 * ((discard (log X):ℝ)* (discard (log X)* (discard (log X)*
      ((Fintype.card (Dyads.Bins (bits (log X))):ℝ) * (m₁ * (m₂ * (m₁*(m₂:ℝ)))))))) ≤
      small X := by
  let h := horizon t
  have b := Rates.bitPrice h
  have a := Rates.tinyLog h
  have l := Real.rpow_le_rpow_of_exponent_le h.one
    (by norm_num : (0.038:ℝ) ≤ 0.07)
  let r := exp ((log X)^(0.07:ℝ))
  have p : 1 ≤ r := Real.one_le_exp (by have := h.one;positivity)
  have q : (discard (log X):ℝ) ≤ r := Nat.floor_le (exp_pos _).le
  have e₁ : (m₁:ℝ) ≤ r := c.trans (Real.exp_le_exp.mpr l)
  have e₂ : (m₂:ℝ) ≤ r := f.trans (Real.exp_le_exp.mpr l)
  have w : (Fintype.card (Dyads.Bins (bits (log X))):ℝ) ≤ (2*r)^2 := by
    rw [Dyads.bins,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
    apply pow_le_pow_left₀ (by positivity)
    change (bits (log X):ℝ) ≤ r at b
    linarith
  have y := t.sp
  apply le_trans (b:=2 * (r*(r*(r*((2*r)^2*(r*(r*(r*r))))))))
  · gcongr
  apply (Real.log_le_log_iff (by unfold r;positivity) y).mp
  unfold r
  simp (disch := positivity) only [Real.log_mul,Real.log_pow,Real.log_exp,t.log_small]
  push_cast
  unfold eta
  linarith only [a,Real.log_two_lt_d9,t.huge]

end Gap287.G41.Detector.Sheet
end G41DetectBins
