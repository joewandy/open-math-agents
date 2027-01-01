import G41ClassicalFourier
import G41TraceSum
import G41SignedIndex
import G41FourierPrice
import G41ClassicalPhysical
import Erdos287.RootDistributionReduction.ModerateTypeI.FirstMellin.SecondPoisson.RoundedWindow.Counting

noncomputable section G41DetectLevels

/-! The geometric multiplier has a bounded ratio range. Twenty
intervals suffice uniformly for all levels of one spectral block. -/
namespace Gap287.G41.Detector
open Erdos287 Erdos287.ClassicalDI ClassicalTransfer
open Finset DIAverage DIBilinear
open scoped Classical
set_option maxHeartbeats 2200000

def bottom (R : ℝ) := max 1 ⌊R/4⌋₊
def dyad (R : ℝ) (n : ℕ) := bottom R * 2^n

theorem short_cover {a b n : ℕ} (p : a ≤ b) (e : b ≤ a*2^(n+1)) :
    ∃ i ∈ range (n+1), b ∈ TraceSum.interval (a*2^i) := by
  induction n with
  | zero =>
    refine ⟨0,mem_range.mpr (by decide),?_⟩
    simp only [TraceSum.interval,mem_Icc,pow_zero,mul_one]
    simp only [zero_add,pow_one] at e
    exact ⟨p,e.trans_eq (mul_comm ..)⟩
  | succ n ih =>
    by_cases h : b ≤ a*2^(n+1)
    · obtain ⟨i,r,v⟩ := ih h
      exact ⟨i,mem_range.mpr ((mem_range.mp r).trans (by omega)),v⟩
    refine ⟨n+1,mem_range.mpr (by omega),mem_Icc.mpr ⟨(lt_of_not_ge h).le,?_⟩⟩
    exact e.trans_eq (by rw [pow_succ _ (n+1)];ring)

theorem heights {U V : ℝ} (p : 0 < U) (q : 0 < V) (d : coprimeDyadicPairs U V) :
    U*V ≤ (level d:ℝ) ∧ (level d:ℝ) ≤ 4*(U*V) := by
  obtain ⟨⟨u₁,u₂⟩,⟨v₁,v₂⟩⟩ := dyadicPairWindow_bounds p.le q.le d.val
  change U*V ≤ ((d.val.val.1*d.val.val.2:ℕ):ℝ) ∧ ((d.val.val.1*d.val.val.2:ℕ):ℝ) ≤ _
  rw [Nat.cast_mul]
  exact ⟨mul_le_mul u₁ v₁ q.le (by positivity),
    (mul_le_mul u₂ v₂ (by positivity) (by positivity)).trans_eq (by ring)⟩

theorem levels_cover {U V T R : ℝ} (p : 0 < U) (q : 0 < V) (t : 0 < T) (r : 0 < R)
    (d : coprimeDyadicPairs U V) (c : ℕ+)
    (e : c ∈ IntervalMean.sourceExchangeLevels (level d : ℝ) T (U*V/T*R)) :
    ∃ i ∈ range 20, c.val ∈ TraceSum.interval (dyad R i) := by
  have l := heights p q d
  obtain ⟨a,b⟩ := (IntervalMean.mem_sourceExchangeLevels _ _ _ c).mp e
  have y : T*(U*V/T*R) = U*V*R := by field_simp
  rw [y] at a b
  have u := mul_pos p q
  have z : 0 < (level d:ℝ) := u.trans_le l.1
  have lo : R/4 < (c:ℝ) := by
    apply lt_of_le_of_lt _ a
    rw [le_div_iff₀ z]
    exact (mul_le_mul_of_nonneg_left l.2 (by positivity : 0 ≤ R/4)).trans_eq (by ring)
  have hi : (c:ℝ) ≤ 100000*R := by
    apply b.trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [div_le_iff₀ z]
    exact (mul_le_mul_of_nonneg_right l.1 r.le).trans_eq (mul_comm ..)
  have d0 : bottom R ≤ c.val := max_le c.pos (Nat.floor_le_of_le lo.le)
  have d1 : c.val ≤ bottom R*2^20 := by
    have m : R/4 < (bottom R:ℝ) + 1 := by
      apply (Nat.lt_floor_add_one _).trans_le
      exact add_le_add_left (Nat.cast_le.mpr (le_max_right 1 _)) _
    have n : (1:ℝ) ≤ bottom R := by exact_mod_cast le_max_left (1:ℕ) ⌊R/4⌋₊
    have v : (c.val:ℝ) ≤ (bottom R:ℝ)*2^20 := by
      change (c.val:ℝ) ≤ 100000*R at hi
      linarith
    exact_mod_cast v
  exact short_cover (n:=19) d0 d1

end Gap287.G41.Detector
end G41DetectLevels

noncomputable section G41DetectBook

/-! No free loss in the geometric multiplier. All twenty possible
dyadic groups use the same absolute scales and the largest price. -/
namespace Gap287.G41.Detector.Chart
open Finset Gap287.G41.Detector.Chart.Place
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

def shrink (s : Column.Sizes) (B : ℕ) (h : 0 < B) (l : B ≤ s.B) : Column.Sizes :=
  { s with
    B := B
    bp := h
    gain := by
      apply le_trans _ s.gain
      gcongr }

theorem decrease {s : Column.Sizes} {B : ℕ} {h : 0 < B} {l : B ≤ s.B}
    {k : ℕ} {x : ℝ} (g : Lattice.Scale s k x) :
    Lattice.Scale (shrink s B h l) k x := by
  refine ⟨g.param,g.loc,g.paid,?_,?_⟩
  · apply le_trans _ g.base
    dsimp only [shrink]
    gcongr
  apply le_trans _ g.product
  have a := zero_le_one.trans s.zp
  dsimp only [shrink]
  gcongr

theorem cut {s : Column.Sizes} {B : ℕ} {h : 0 < B} {l : B ≤ s.B} {C : ℝ}
    (g : (s.F:ℝ)*s.B*s.Q^2*s.D^4 ≤ C*s.J^2) :
    let p := shrink s B h l
    (p.F:ℝ)*p.B*p.Q^2*p.D^4 ≤ C*p.J^2 := by
  dsimp only [shrink]
  apply le_trans _ g
  gcongr

theorem fixed {s : Column.Sizes} {B : ℕ} {h : 0 < B} {l : B ≤ s.B} {C Z : ℝ}
    (cp : 1 ≤ C) (g : (s.F:ℝ)*s.B*s.Q^2*s.D^4 ≤ C*s.J^2) :
    payout (shrink s B h l) Z C cp (cut g) = payout s Z C cp g := rfl

variable {s : Column.Sizes} {α : ℤ} {L : Chart s.Δ α} {j : ℕ}
    {U V R t ω Z M N κ G x C : ℝ} {τ m k : ℕ}

def book (p : Params s α L Z M N κ) (g : Radii s j G) (f : Fit s α L G M N κ τ m)
    (cp : 1 ≤ C) (gain : (s.F:ℝ)*s.B*s.Q^2*s.D^4 ≤ C*s.J^2) (y : Lattice.Scale s k x)
    (r : 0 < R) (b : dyad R 19 ≤ s.B) (u : 0 < U) (v : 0 < V) (t ω : ℝ) :
    (L.weights j U V (U*V/Slices.T j*R) t ω).Ledger (20*payout s Z C cp gain) := by
  let W := U*V/Slices.T j*R
  let d := L.weights j U V W t ω
  have e (a : Place (s:=s) L j U V W t ω) :=
    levels_cover u v (Slices.pos j) r a.val.1 a.c a.inside.1
  let key := fun a : Place (s:=s) L j U V W t ω => (e a).choose
  refine ⟨ℕ,range 20,key,fun _ => payout s Z C cp gain,fun a _ => (e a).choose_spec.1,?_,?_⟩
  · intro i hi
    have low : 0 < dyad R i := Nat.mul_pos (lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..))
      (by positivity)
    have high : dyad R i ≤ s.B := by
      apply le_trans _ b
      have hi' : i ≤ 19 := by have := mem_range.mp hi;omega
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hi')
    let q := shrink s (dyad R i) low high
    let r' : Params q α L Z M N κ :=
      ⟨p.positive,p.abs,p.z,p.mp,p.np,p.kp,p.single,p.test,p.ranges,p.geometry⟩
    let f' : Fit q α L G M N κ τ m := ⟨f.z,f.div,f.mult,f.gc,f.amount⟩
    rw [← fixed (B:=dyad R i) (h:=low) (l:=high) cp gain]
    refine grouped _ r' ⟨g.gp,g.bounds⟩ f' ?_ cp (cut gain) (decrease y)
    intro a ha
    change a.c.val ∈ TraceSum.interval (dyad R i)
    have hkey : key a = i := (@Finset.mem_filter _ (fun b => key b = i)
      (fun b => Classical.decEq ℕ (key b) i) _ _).mp ha |>.2
    rw [← hkey]
    exact (e a).choose_spec.2
  simp

end Gap287.G41.Detector.Chart
end G41DetectBook

noncomputable section G41DetectBound

/-! The post-Cauchy determinant estimate, including the spacing
bound and geometric trace on the very same coefficient table. -/
namespace Gap287.G41.Detector.Chart
open Erdos287 Erdos287.PairPrimeMoment Erdos287.ClassicalDI.CorrectedBound
open Erdos287.DIAverage Erdos287.DIMellin Finset
open Gap287.Signed ClassicalTransfer Spacing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
attribute [local irreducible] DICutoff.order

variable {s : Column.Sizes} {α : ℤ} {L : Chart s.Δ α} {j : ℕ}
    {U V R Z M N κ G x C : ℝ} {τ m k : ℕ}

theorem payout_pos (cp : 1 ≤ C) (gain : (s.F:ℝ)*s.B*s.Q^2*s.D^4 ≤ C*s.J^2)
    (p : 1 ≤ Z) : 0 ≤ payout s Z C cp gain := by
  let a := Lift.dataShape s C cp gain
  change 0 ≤ tariff Z (Lift.price a)
  have v := a.vp
  have y := a.tp
  have c := zero_le_one.trans a.cp
  have z := zero_le_one.trans a.zp
  have u := zero_le_one.trans p
  unfold tariff Lift.price
  positivity

theorem determinant {ε X D C₀ F : ℝ}
    (p : Params s α L Z M N κ) (g : Radii s j G) (f : Fit s α L G M N κ τ m)
    (cp : 1 ≤ C) (gain : (s.F:ℝ)*s.B*s.Q^2*s.D^4 ≤ C*s.J^2) (y : Lattice.Scale s k x)
    (r : Ranges ε X U V D C₀ (Slices.T j))
    (hY : 100 * Real.exp 6 ≤ height U V C₀ (30 * X ^ ε * max 1 (V * C₀ / D)) (Slices.T j))
    (hW : 1 ≤ U*V/Slices.T j*R) (hR : 0 < R)
    (b : dyad R 19 ≤ s.B) (hF : 1 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F)
    (negW : Bool)
    {P : Finset Products} {J L₀ H A G₀ K F₀ : ℝ}
    {C₁ τ₁ : ℕ}
    (d : Norm.Prepared s.Δ α (L.terms j) P J L₀ F₀ C₁)
    (w : Norm.Paid s.Δ α (L.terms j) P J τ₁)
    (hp : 0 ≤ H) (price : ∀ a ∈ L.live j, ‖L.coeffAt j a‖ ≤ H)
    (apos : 0 < A) (gpos : 1 ≤ G₀) (kpos : 0 < K)
    (bp : ∀ x ∈ P, Spacing.Block A G₀ K x) (fp : 0 ≤ F₀)
    (jp : 1 ≤ J) (lp : 0 < L₀) (cpos : 0 < C₁) (len : J*L₀ ≤ A) :
    ‖physical D C₀ (Slices.T j) U V negW (L.dictionary j)‖ ≤
      physicalPrice ε X U V D C₀ (Slices.T j) R F
        (16*K^3*(1+2*(C₁:ℝ)^2*K)*C₁*((m:ℝ)*H)^2*(τ₁:ℝ)^16*F₀*A^2*J^2*(1+Real.log J))
        (20*payout s Z C cp gain) := by
  refine physical_block r hY hW hF hdiv negW _ (L.energy_paid _ _ _ _ _ d w f.mult hp price
    apos gpos kpos bp fp jp lp cpos len) (mul_nonneg (by norm_num) (payout_pos cp gain p.z)) ?_
  intro _
  exact L.joint j _ _ _ _ negW fun t ω => ⟨book p g f cp gain y hR b
    (zero_lt_one.trans r.u) (zero_lt_one.trans_le r.v) t ω⟩

end Gap287.G41.Detector.Chart
end G41DetectBound

noncomputable section G41DetectPrices

/-! Cost of the classical spectral estimate with a common allowance.
The completion height may exceed the level by that allowance.
Only the exceptional factor carries the fourth root. -/
namespace Gap287.G41.Invoice
open Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound
open IntervalMean ClassicalTransfer
set_option maxHeartbeats 2100000
set_option backward.isDefEq.respectTransparency false

structure Base (B L P F : ℝ) : Prop where
  big : 10^24 ≤ B
  lp : 1 ≤ L
  pp : 1 ≤ P
  fp : 1 ≤ F
  spread : 1+P/L ≤ B
  first : averagedMassConstant*F*L^(5*d) ≤ B
  other : 3*F*(initialConstant*(8*L*max P (L^2))^epsilon) ≤ B
  tail : 8*Real.exp 301000 ≤ B

variable {B L P F Q R E H : ℝ}
    (g : Base B L P F)

theorem Base.low (h : Base B L P F) : 1 ≤ B := by linarith only [h.big]
theorem Base.ten (h : Base B L P F) : 10 ≤ B := by linarith only [h.big]

include g in
theorem top {p : ℝ} (h : p ≤ P) : L+p ≤ B*L := by
  have a : 0 < L := zero_lt_one.trans_le g.lp
  have k := (div_le_iff₀ a).mp (show P/L ≤ B-1 by linarith only [g.spread])
  linarith only [h,k]

include g in
theorem first {p : ℝ} (hp : 0 ≤ p) (h : p ≤ P) :
    firstPrice L p F ≤ B^3 * L * P := by
  have b := zero_lt_one.trans_le g.low
  have l := zero_lt_one.trans_le g.lp
  have v := zero_lt_one.trans_le g.fp
  have r := top g h
  have t : 5*L+p ≤ 5*(B*L) := by linarith only [r,hp]
  have y : 0 ≤ 8*L*max p (L^2) := by positivity
  have w := initialConstant_pos
  have e := epsilon_pos
  rw [firstPrice]
  split
  · exact mul_le_mul (mul_le_mul_of_nonneg_right (g.first.trans (le_self_pow₀ g.low
      (by norm_num))) l.le) h hp (by positivity)
  have a : 3*F*(initialConstant*(8*L*max p (L^2))^epsilon) ≤ B := by
    apply le_trans _ g.other
    gcongr
  have f : 8*Real.exp 301000 * (L+p) * p ≤ B * (B*L) * P := by
    have v := g.tail
    gcongr
  unfold initialPrice
  have z := mul_le_mul (mul_le_mul a h hp b.le) t (by positivity) (mul_nonneg b.le (hp.trans h))
  have d : 6*B^2 ≤ B^3 := by
    calc
      _ ≤ B*B^2 := by gcongr;linarith only [g.ten]
      _ = _ := by ring
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right d l.le) (hp.trans h))
  convert add_le_add f z using 1 <;> ring

structure Tail (B L Q R E H : ℝ) : Prop where
  qp : 0 < Q
  small : Q ≤ L
  rp : 1 ≤ R
  ep : 0 ≤ E
  high : 0 ≤ H
  gain : H ≤ B*E
  cost : traceFactor (L/Q*R) ≤ B

variable (a : Tail B L Q R E H)

include g a in
theorem last :
    rightPrice L Q (L/Q*R) E H ≤ B^3 * E := by
  have b := zero_lt_one.trans_le g.low
  have l := zero_lt_one.trans_le g.lp
  have u := a.ep
  have q := a.qp
  have z : 1+Q/L ≤ 2 := by linarith [(div_le_one l).mpr a.small]
  have u₁ : Real.exp 301000 + 100000000 ≤ 2*B := by linarith only [g.tail,g.big]
  have be : 4*B ≤ B^3 := by
    have f := mul_le_mul_of_nonneg_right (show 4 ≤ B by linarith only [g.ten]) b.le
    simpa [sq] using f.trans (show B*B ≤ B^3 by
      rw [← sq];exact pow_le_pow_right₀ g.low (by decide))
  rw [rightPrice]
  split
  · exact mul_le_mul_of_nonneg_right
       ((mul_le_mul u₁ z (by positivity) (by positivity)).trans (by linarith only [be])) u
  have r : 16*(10:ℝ)^21 ≤ B := by linarith only [g.big]
  have x := mul_le_mul_of_nonneg_right (mul_le_mul a.cost z (by positivity) b.le) u
  have y := mul_le_mul r a.gain a.high b.le
  have f : 2*B+B*B ≤ B^3 := by
    have h := mul_le_mul_of_nonneg_right (show 3 ≤ B by linarith only [g.ten]) (sq_nonneg B)
    nlinarith only [h,mul_le_mul_of_nonneg_right g.low b.le]
  exact (add_le_add x y).trans ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right f u))

def exc (U V C R : ℝ) :=
  max 1 (C^2*V/((U*V)^2*R)) ^ (1/4:ℝ)

theorem exc_one (U V C R : ℝ) : 1 ≤ exc U V C R :=
  Real.one_le_rpow (le_max_left ..) (by norm_num)

theorem exc_le {U V C R : ℝ} (v : 0 ≤ V) (r : 0 ≤ R) :
    max 1 ((C / (2*Real.pi))^2 * V / ((U*V)^2*R)) ^ (1/4:ℝ) ≤ exc U V C R := by
  have h : (C / (2*Real.pi))^2 ≤ C^2 := by
    rw [div_pow]
    exact div_le_self (sq_nonneg _) (one_le_pow₀ (by linarith [Real.pi_gt_three]))
  unfold exc
  gcongr

end Gap287.G41.Invoice
end G41DetectPrices

noncomputable section G41DetectSquare

/-! Convert both square roots and the regular contribution into
one bound, keeping the exceptional factor separate. -/
namespace Gap287.G41.Invoice
open Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound
open IntervalMean ClassicalTransfer
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

variable {B U V D C P Q F Y R E H p : ℝ} (g : Base B (U*V) P F)
    (a : Tail B (U*V) Q R E H)

def price (U V D C P R E : ℝ) :=
  D * U * Real.sqrt (V*P) * Real.sqrt E * exc U V C R

include g in
theorem one (u : 0 ≤ U) (v : 0 ≤ V) (d : 0 ≤ D) (h : 1 ≤ p) (l : p ≤ P) :
    Real.sqrt (2*D^2*U*firstPrice (U*V) p F) ≤ B^2*D*U*Real.sqrt (V*P) := by
  have p₁ := zero_le_one.trans g.pp
  have b := zero_le_one.trans g.low
  have z : 2 * B^3 ≤ B^4 := by
    exact (mul_le_mul_of_nonneg_right (show 2 ≤ B by linarith only [g.ten])
      (by positivity : 0 ≤ B^3)).trans_eq (by ring)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  calc
    _ ≤ 2*D^2*U*(B^3*(U*V)*P) :=
      mul_le_mul_of_nonneg_left (first g (zero_le_one.trans h) l) (by positivity)
    _ = (2*B^3)*(D^2*U^2*(V*P)) := by ring
    _ ≤ B^4*(D^2*U^2*(V*P)) := mul_le_mul_of_nonneg_right z (by positivity)
    _ = _ := by ring

include g a in
theorem two :
    Real.sqrt (rightPrice (U*V) Q (U*V/Q*R) E H) ≤ B^2*Real.sqrt E := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt a.ep,← pow_mul]
  exact (last g a).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ g.low (by decide)) a.ep)

theorem price_nonneg (u : 0 ≤ U) (d : 0 ≤ D) : 0 ≤ price U V D C P R E :=
  mul_nonneg (by positivity) (zero_le_one.trans (exc_one ..))

include g a in
theorem entire (u : 0 ≤ U) (v : 0 ≤ V) (d : 0 ≤ D)
    (h : 1 ≤ p) (l : p ≤ P) (y : 1 ≤ Y)
    (exp : 2*(Real.exp 200*(1+Real.log (2*Y))) ≤ B) :
    payment U V D C p Q Y R F E H ≤ B^5 * price U V D C P R E := by
  have z := exc_le (U:=U) (C:=C) v (zero_le_one.trans a.rp)
  have w := one g u v d h l
  have b := zero_le_one.trans g.low
  have hlog := Real.log_nonneg (show 1 ≤ 2*Y by linarith)
  have c := zero_le_one.trans (exc_one U V C R)
  have k := two g a
  have m := mul_le_mul exp z (Real.rpow_nonneg (zero_le_one.trans (le_max_left ..)) _) b
  unfold payment
  apply (mul_le_mul (mul_le_mul m w (Real.sqrt_nonneg _) (by positivity)) k
    (Real.sqrt_nonneg _) (by positivity)).trans
  exact le_of_eq (by unfold price;ring)

include g a in
theorem hol (u : 0 ≤ U) (v : 0 ≤ V) (d : 0 ≤ D)
    (h : 1 ≤ p) (l : p ≤ P) :
    holomorphicSourceBudget U V p Q D E ≤ B^2 * price U V D C P R E := by
  have b := zero_lt_one.trans_le g.low
  have l₀ := zero_lt_one.trans_le g.lp
  have hp := zero_le_one.trans h
  have q := a.qp
  have x : 1+p/(U*V) ≤ B :=
    (add_le_add le_rfl (div_le_div_of_nonneg_right l l₀.le)).trans g.spread
  have z : 1+Q/(U*V) ≤ B := by linarith only [g.ten,(div_le_one l₀).mpr a.small]
  have w : Real.sqrt ((1+p/(U*V))*(1+Q/(U*V))) ≤ B := Real.sqrt_le_iff.mpr
    ⟨b.le,by rw [sq];exact mul_le_mul x z (by positivity) b.le⟩
  have y := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left l v)
  have ct : 1600 ≤ B := by linarith only [g.big]
  unfold holomorphicSourceBudget
  calc
    _ ≤ B*D*U*Real.sqrt (V*P)*B*Real.sqrt E := by gcongr
    _ ≤ B*D*U*Real.sqrt (V*P)*B*Real.sqrt E*exc U V C R :=
      le_mul_of_one_le_right (by positivity) (exc_one ..)
    _ = _ := by unfold price;ring

include g a in
theorem signed (u : 0 ≤ U) (v : 0 ≤ V) (d : 0 ≤ D)
    (h : 1 ≤ p) (l : p ≤ P) (y : 1 ≤ Y)
    (exp : 2*(Real.exp 200*(1+Real.log (2*Y))) ≤ B) (opp : Bool) :
    signedPrice U V D C p Q Y R F E H opp ≤ B^6 * price U V D C P R E := by
  have k := entire (C:=C) g a u v d h l y exp
  have c := price_nonneg (V:=V) (C:=C) (P:=P) (R:=R) (E:=E) u d
  have b := zero_lt_one.trans_le g.low
  rw [signedPrice]
  split
  · have q : Real.pi/2 ≤ B := by linarith only [g.ten,Real.pi_lt_four]
    exact (mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ Real.pi/2)).trans
      ((mul_le_mul_of_nonneg_right q (by positivity)).trans_eq (by ring))
  have r : B^2 + B^5 ≤ B^6 := by
    have m := mul_le_mul_of_nonneg_right (show 2 ≤ B by linarith only [g.ten])
      (by positivity : 0 ≤ B^5)
    linarith only [pow_le_pow_right₀ g.low (by decide : 2 ≤ 5),m]
  exact (add_le_add (hol (C:=C) g a u v d h l) k).trans
    ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right r c))

end Gap287.G41.Invoice
end G41DetectSquare

noncomputable section G41DetectTrim

/-! Pay the disjoint completion windows once. The term from zero
frequency needs Q ≤ UV. No lower bound on a nonzero difference is used. -/
namespace Gap287.G41.Invoice
open Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound
open PairPrimeMoment DIMellin Finset ClassicalTransfer Gap287.Signed
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] DICutoff.order

variable {B U V D C P Q F Y R E H p X ε : ℝ}
    (g : Base B (U*V) P F) (a : Tail B (U*V) Q R E H)
    (r : Ranges ε X U V D C Q)

include g a r in
theorem cut (ht : 1+Real.log (2*Q) ≤ B) (hv : 1+Real.log (4*V) ≤ B) :
    Real.sqrt (160000 * D ^ 2 * U * (2 * Q) * (1+Real.log (2*Q))^3 *
      (1+Real.log (4*V))^3 * E) ≤ B^4 * price U V D C P R E := by
  have b := zero_lt_one.trans_le g.low
  have u := zero_lt_one.trans r.u
  have v := zero_lt_one.trans_le r.v
  have d := zero_lt_one.trans_le r.d
  have er := a.ep
  have x := Real.log_nonneg (show 1 ≤ 2*Q by linarith only [r.t])
  have z := Real.log_nonneg (show 1 ≤ 4*V by linarith only [r.v])
  have k : 320000 ≤ B^2 := by
    have y : 320000 ≤ B := by linarith only [g.big]
    exact y.trans (le_self_pow₀ g.low (by norm_num))
  unfold price
  have pp := zero_le_one.trans g.pp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right (by positivity) (exc_one U V C R)) (by positivity))
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow (B^4),mul_pow _ (Real.sqrt E),mul_pow _ (Real.sqrt (V*P)),
    Real.sq_sqrt er,Real.sq_sqrt (by positivity)]
  have t := a.small
  calc
    _ ≤ 160000*D^2*U*(2*(U*V))*B^3*B^3*E := by gcongr
    _ = 320000*(D^2*U^2*V*B^6*E) := by ring
    _ ≤ B^2*(D^2*U^2*(V*P)*B^6*E) := by
      have h := le_mul_of_one_le_right v.le g.pp
      gcongr
    _ = _ := by ring

include g r in
theorem edge (c₀ : 100000 * (16 * ((DICutoff.order : ℝ) + 1)) ^ DICutoff.order ≤ B)
    (e₀ : 6 ≤ ε * (DICutoff.order : ℝ)) :
    100000 * (16 * ((DICutoff.order : ℝ) + 1)) ^ DICutoff.order *
        X ^ (6 - ε * (DICutoff.order : ℝ)) * Real.sqrt E ≤
      B * price U V D C P R E := by
  have x := Real.rpow_le_one_of_one_le_of_nonpos r.cap (sub_nonpos.mpr e₀)
  have b := zero_le_one.trans g.low
  have f := mul_le_mul c₀ x (Real.rpow_nonneg (zero_le_one.trans r.cap) _) b
  rw [mul_one] at f
  apply mul_le_mul f _ (Real.sqrt_nonneg _) b
  unfold price
  have h := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le r.d r.u.le)
    (Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le r.v g.pp))
  exact (le_mul_of_one_le_left (Real.sqrt_nonneg E) h).trans
    (le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans h) (Real.sqrt_nonneg E))
      (exc_one ..))

def topWindow (ε X V C D : ℝ) := 30*X^ε*max 1 (V*C/D)

structure Limits (B ε X U V C D Q : ℝ) : Prop where
  constant : 100000 * (16 * ((DICutoff.order : ℝ) + 1)) ^ DICutoff.order ≤ B
  tail : 6 ≤ ε * (DICutoff.order : ℝ)
  source : Real.exp 1000000 ≤ B
  q : 1+Real.log (2*Q) ≤ B
  v : 1+Real.log (4*V) ≤ B
  height : 2*(Real.exp 200*(1+Real.log (2*height U V C 1 Q))) ≤ B
  count : 1+2*Real.log (completionHeight ε X V C D) ≤ B

variable (m : Limits B ε X U V C D Q)

include g a r m in
theorem window (h : 1 ≤ p) (l : p ≤ P)
    (hy : 100*Real.exp 6 ≤ height U V C P Q) :
    windowPrice U V D C Q R F E H p ≤ B^7 * price U V D C P R E := by
  have v := zero_lt_one.trans_le r.v
  have c := zero_lt_one.trans_le r.c
  have d := zero_le_one.trans r.d
  have u := (zero_lt_one.trans r.u).le
  have b := zero_le_one.trans g.low
  have y : 1 ≤ height U V C p Q :=
    (show (1 : ℝ) ≤ 100*Real.exp 6 by
      linarith only [Real.one_le_exp (show (0:ℝ) ≤ 6 by norm_num)]).trans
        (hy.trans (height_antitone v c h a.qp l))
  have e : 2*(Real.exp 200*(1+Real.log (2*height U V C p Q))) ≤ B := by
    have j := height_antitone (U:=U) v c le_rfl a.qp h
    have y₀ := zero_lt_one.trans_le y
    apply le_trans _ m.height
    gcongr
  have s : fixedSourceCost 0 (2*V*C/D) p ≤ B := by
    simp only [fixedSourceCost,naturalSourceGain,abs_zero,add_zero,one_pow,one_mul]
    exact (mul_le_of_le_one_right (Real.exp_pos _).le (min_le_left ..)).trans m.source
  unfold windowPrice
  apply (mul_le_mul_of_nonneg_left (max_le (signed g a u v.le d h l y e false)
    (signed g a u v.le d h l y e true)) (fixedSourceCost_nonneg ..)).trans
  apply (mul_le_mul_of_nonneg_right s
    (mul_nonneg (pow_nonneg b _) (price_nonneg u d))).trans
  exact le_of_eq (by ring)

theorem cap (r : Ranges ε X U V D C Q)
    (g : Base B (U*V) (topWindow ε X V C D) F)
    (a : Tail B (U*V) Q R E H)
    (m : Limits B ε X U V C D Q)
    (hy : 100*Real.exp 6 ≤ height U V C (topWindow ε X V C D) Q) :
    physicalPrice ε X U V D C Q R F E H ≤
      B^9 * price U V D C (topWindow ε X V C D) R E := by
  let w := price U V D C (topWindow ε X V C D) R E
  have z : 0 ≤ w := price_nonneg (zero_lt_one.trans r.u).le (zero_le_one.trans r.d)
  have b := zero_lt_one.trans_le g.low
  have k : ((indices ε X V C D).card : ℝ) ≤ B := by
    rw [indices,card_range]
    exact (secondHRoundIndex_log_bound (show 1 ≤ completionHeight ε X V C D from
      le_trans (by norm_num) (completionHeight_ge_two r.cap r.eps))).trans m.count
  have sum : ∑ j ∈ indices ε X V C D, windowPrice U V D C Q R F E H
      (secondHWindowScale j) ≤ B*(B^7*w) := by
    calc
      _ ≤ ∑ _j ∈ indices ε X V C D, B^7*w := by
        apply sum_le_sum
        intro j hj
        exact window g a r m (in_range r hj).1 (in_range r hj).2 hy
      _ ≤ _ := by rw [sum_const,nsmul_eq_mul];gcongr
  have k₀ : B^4 + B + 2*B^8 ≤ B^9 := by
    have y := mul_le_mul_of_nonneg_right (show 4 ≤ B by linarith only [g.ten])
      (pow_nonneg b.le 8)
    linarith only [pow_le_pow_right₀ g.low (by decide : 4 ≤ 8),
      le_self_pow₀ g.low (by decide : 8 ≠ 0),y]
  apply le_trans _ (mul_le_mul_of_nonneg_right k₀ z)
  unfold physicalPrice endTerms
  apply (add_le_add (add_le_add (cut g a r m.q m.v) (edge g r m.constant m.tail))
    (mul_le_mul_of_nonneg_left sum (by norm_num : (0:ℝ) ≤ 2))).trans
  exact le_of_eq (by unfold w;ring)

end Gap287.G41.Invoice
end G41DetectTrim
