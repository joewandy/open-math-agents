import G41PanelEvent
import G41DoubleGridFits
import G41DoubleApplySlots

noncomputable section G41DetectOuter

/-! The first-square cost at actual lengths. Both copies of the
unshared product may choose different subproducts. The ranks of
complementary and selected labels are charged separately. -/
namespace Gap287.G41.Detector.Sheet.Binding
open Double Double.Rates Invoice Chart Finset Real Erdos287
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

variable {I J A B Y Z : Type} {k N m n F U : ℕ} {X Q S R M : ℝ}
    {o : Bars (log X)} {α : ℤ} {f : Double.Family I J}
    {p : Plans f α A Y B Z}

def limit (a : ℝ) := 2*exp a
def remaining (R a : ℝ) := 2*(R/exp a)
def cost (o : Bars (log X)) (R : ℝ) (m n : ℕ) :=
  Plans.firstCost (discard (log X)) m n (remaining R o.a) (remaining R o.b)
def fibres (X : ℝ) (m n : ℕ) :=
  Plans.fibreCost (discard (log X)) m n (Rates.weights (log X))

variable (t : Invoice.Scale k X) (g : Profile o Q S R M N)

include t g in
theorem outside (mp : 0 < m) (np : 0 < n) (a : (m:ℝ) ≤ Rates.weights (log X))
    (b : (n:ℝ) ≤ Rates.weights (log X)) :
    Exterior o R (cost o R m n) (2*Q) Q (limit o.ε*limit o.ε) (fibres X m n)
      (small X^2) (Rates.weights (log X)*Rates.weights (log X))
      (limit o.a*limit o.b) (budget o) := by
  have h := horizon t
  have dp : 0 < discard (log X) := Rates.divisorPos h
  have y : 0 < Rates.weights (log X) := exp_pos _
  have z := t.sp
  have qp := g.qp
  have rp := g.rp
  have i := Real.log_le_log (Nat.cast_pos.mpr mp) a
  have j := Real.log_le_log (Nat.cast_pos.mpr np) b
  have w := (tolerance_log t).2.1
  have d := (tolerance_log t).1
  unfold cost Plans.firstCost fibres Plans.fibreCost remaining budget limit
  refine ⟨by positivity,by positivity,qp,by positivity,by positivity,by positivity,
    by positivity,by positivity,exp_pos _,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    simp (disch := positivity) only [Real.log_mul,Real.log_div,Real.log_pow,Real.log_exp,
      t.log_small]
    try push_cast
    unfold Bars.margin
    try unfold eta
    linarith only [w,d,i,j,t.huge,Real.log_two_lt_d9]

include t g in
theorem divisors (u : (U:ℝ) ≤ Rates.weights (log X)*R) :
    ∀ n ∈ Icc 1 (N*U), (n.divisors.card:ℝ) ≤ small X := by
  have y := g.rp
  have z : (0:ℝ) < N := Nat.cast_pos.mpr g.np
  have r := zero_lt_one.trans_le t.x
  have w : 0 < Rates.weights (log X) := exp_pos _
  intro n hn
  apply t.divisor
  apply (Nat.cast_le.mpr (mem_Icc.mp hn).2).trans
  rw [Nat.cast_mul]
  apply (mul_le_mul_of_nonneg_left u z.le).trans
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul z.ne' (by positivity),Real.log_mul w.ne' y.ne',Real.log_pow]
  push_cast
  linarith only [o.high,g.column,(tolerance_log t).2.1,t.huge]

structure Inventory (o : Bars (log X)) (R : ℝ) (p : Plans f α A Y B Z) (m n : ℕ) : Prop where
  left : p.left.Size (remaining R o.a) (limit o.ε) (limit o.a) (Rates.weights (log X)) m
  right : p.right.Size (remaining R o.b) (limit o.ε) (limit o.b) (Rates.weights (log X)) n
  l : Double.Multiplicity p.left.selected p.left.a m
  r : Double.Multiplicity p.right.selected p.right.a n
  mp : 0 < m
  np : 0 < n
  m₀ : (m:ℝ) ≤ Rates.weights (log X)
  n₀ : (n:ℝ) ≤ Rates.weights (log X)

include t g in
theorem weighted (mp : 1 ≤ M) (d : layout (window mp) f (log X) S R F U)
    (su : ∀ i ∈ f.outside, (d.shared i:ℝ) ≤ Rates.weights (log X)*S)
    {γ : ℕ → ℂ} (s : prepared (log X) S F U N γ)
    (sn : S*tolerance (log X) ≤ N) (qm : S*R*Rates.guard (log X) ≤ M)
    (mu : M ≤ exp (3*log X)) (nl : log N ≤ 2*log X)
    (targets : Targets d)
    (h : Hits (window mp) f N (Rates.weights (log X)) (truncate (cutoff (log X)) γ))
    (b : I → ℕ → ℂ) (support : ∀ i ∈ f.outside, ∀ u ∈ Icc 0 (window mp).Y,
      b i u ≠ 0 → M ≤ u ∧ (u:ℝ) ≤ 4*M)
    (en : ∀ i ∈ f.outside, (∑ u ∈ Icc 0 (window mp).Y, ‖b i u‖ ^ 2) ≤
      M*Rates.weights (log X))
    (nz : α ≠ 0) (a : |(α:ℝ)| ≤ exp ((log X)^(0.1:ℝ)))
    (price : Inventory o R p m n) (c : Chosen o p) (z : Outer o Q S p)
    (e : Edged o N (truncate (cutoff (log X)) γ) p) :
    ‖f.weighted (window mp) N (truncate (cutoff (log X)) γ) b‖ ≤
      M*N*(Real.sqrt (Real.sqrt (cutoff (log X))))⁻¹ := by
  have h₀ := horizon t
  have e₀ : p.Edges N (truncate (cutoff (log X)) γ) (lowEnd N (log X))
      (leftEnd o N o.a) (rightEnd o N o.a) (leftEnd o N o.b) (rightEnd o N o.b) := e
  have v := e₀.gridFits h₀ mp d mu nl (divisors t g d.upper) DICutoff.order
  have y := outside t g price.mp price.np price.m₀ price.n₀
  have q := g.qp
  refine Rates.ofSlots h₀ mp d su s sn qm mu nl targets h b support en a p price.left
    price.right (show 0 ≤ 2*Q by positivity) (fun i hi => (z.common i hi).2)
    (grid o N) v (good _) ?_ (charge t (geometry g) y)
  intro G hG l hl C _
  exact paid t g z nz a c e price.l price.r price.m₀ price.n₀ G hG l hl C

end Gap287.G41.Detector.Sheet.Binding
end G41DetectOuter
