import G41FourierNetwork
import G41ClassicalPhysical

noncomputable section G41DetectRoute

/-! Generate the outer lattice boxes directly from two signed
dyadic parameter groups. No divisibility or squarefree condition
on the two auxiliary products is required in this step. -/
namespace Gap287.G41.Detector
open Finset TraceSum
open scoped Classical
set_option maxHeartbeats 3400000

structure Signs (s : Column.Sizes) where
  l : ℤ
  r : ℤ
  left : l.natAbs = s.α
  right : r.natAbs = s.α
  pos : 0 < s.α

namespace Signs
variable {s : Column.Sizes} (z : Signs s) (W : ℝ)

def qleft (i : Index) (q : ℕ) := s.Δ * q * i.d₁ * i.d₂
def qright (i : Index) := s.Δ * i.q' * i.d₃ * i.d₄
def vleft (i : Index) (q : ℕ) := ((s.Δ * q:ℕ):ℤ) * (z.l * i.t)
def vright (i : Index) := ((s.Δ * i.q':ℕ):ℤ) * (z.r * i.t')

def neutral : Trace.Box :=
  ⟨1,1,1,1,1,1,1,1,by decide,by decide,by decide,by decide,by decide⟩

theorem absLeft (i : Index) (q : ℕ) :
    (z.vleft i q).natAbs = s.Δ*q*(s.α*i.t) := by
  simp only [vleft,Int.natAbs_mul,Int.natAbs_natCast,z.left]
theorem absRight (i : Index) :
    (z.vright i).natAbs = s.Δ*i.q'*(s.α*i.t') := by
  simp only [vright,Int.natAbs_mul,Int.natAbs_natCast,z.right]

def seed (i : Index) (q : ℕ) : Trace.Box :=
  if h : paired s.B s.Q s.D s.F i ∧ q ∈ interval s.Q then by
    simp only [TraceSum.paired,interval,mem_Icc] at h
    have bp := s.bp.trans_le h.1.1.1
    have ap := s.qp.trans_le h.1.2.1.1
    have cp := (pow_pos s.dp 2).trans_le h.1.2.2.1.1
    have dp := Nat.zero_lt_one.trans_le h.1.2.2.2.1.1
    have ep := (pow_pos s.dp 2).trans_le h.1.2.2.2.2.1.1
    have fp := Nat.zero_lt_one.trans_le h.1.2.2.2.2.2.1.1
    have gp := s.fp.trans_le h.1.2.2.2.2.2.2.1.1
    have kp := s.fp.trans_le h.1.2.2.2.2.2.2.2.1
    have up := s.qp.trans_le h.2.1
    have δp := s.δp
    have αp := z.pos
    refine ⟨s.Δ*i.b,qleft (s:=s) i q,qright (s:=s) i,z.vleft i q,z.vright i,2*s.A,0,0,
      by positivity,by unfold qleft; positivity,by unfold qright; positivity,?_,?_⟩
    · apply Int.natAbs_pos.mp
      rw [z.absLeft];positivity
    apply Int.natAbs_pos.mp
    rw [z.absRight];positivity
  else neutral

def box (i : Index) (q : ℕ) := Shift.raised s W 0 (z.seed i q)

theorem visible {i : Index} {q : ℕ} (h : paired s.B s.Q s.D s.F i)
    (hq : q ∈ interval s.Q) :
    let a := z.box W i q
    a.A = 2*s.A ∧ a.b = s.Δ*i.b ∧ a.m = s.Δ*q*i.d₁*i.d₂ ∧
    a.n = s.Δ*i.q'*i.d₃*i.d₄ ∧ a.r = z.vleft i q ∧ a.s = z.vright i := by
  simp only [box,Shift.raised,seed,dite_eq_left (And.intro h hq),qleft,qright]
  repeat' constructor

variable {ι : Type} (L : Finset ι) (ind : ι → Index) (param : ι → ℕ)

def outer (hi : ∀ a ∈ L, paired s.B s.Q s.D s.F (ind a))
    : Lattice.Auxiliary s W 0 where
  set := L.image ind
  qs := fun _ => interval s.Q
  boxes := z.box W
  upper := by
    intro i h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact hi a ha
  inner := fun _ _ _ h => h
  fixed := by
    intro i h q u
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    obtain ⟨aa,bb,cc,dd,ee,ff⟩ := z.visible W (hi a ha) u
    exact ⟨aa,bb,cc,dd,(congrArg Int.natAbs ee).trans (z.absLeft _ _),
      (congrArg Int.natAbs ff).trans (z.absRight _),rfl,rfl⟩

variable {U V : ℝ}

def group (h : Shift.Guards s U V W) (f : ι → Tile s.J U V)
    (hi : ∀ a ∈ L, paired s.B s.Q s.D s.F (ind a))
    (hq : ∀ a ∈ L, param a ∈ interval s.Q) : Grouped ι s U V W where
  limits := h
  raw := z.outer W L ind hi
  all := ⟨L,f⟩
  index := ind
  param := param
  out := fun _ h => mem_image_of_mem _ h
  inner := fun a h => hq a h

end Signs
open Signs

end Gap287.G41.Detector
end G41DetectRoute

noncomputable section G41DetectLocal

/-! Local hypotheses on physical parameter rows. They suffice to
price one block with no dependence on the number of unit lifts. -/
namespace Gap287.G41.Detector
open Finset TraceSum
open scoped Classical
set_option maxHeartbeats 3300000

namespace Grouped
variable {ι : Type} {s : Column.Sizes} {U V W : ℝ} (p : Grouped ι s U V W)

structure Conditions (I : Finset ℕ) (m : ℕ) (B : ℝ) : Prop where
  support : ∀ i ∈ p.all.labels, let t := p.all.tile i
    t.a.Supported I ∧ t.b.Supported I
  ranges : ∀ i ∈ p.all.labels, ∃ α F A G D κ : ℝ,
    (p.all.tile i).Range (p.charge i) s.R α F A G D κ
  factor : ∀ i ∈ p.all.labels, let f := (p.all.tile i).p
     s.A^2 * f.x.gcd f.y ≤ f.x * f.y * s.G
  bp : 0 ≤ B
  paid : (m:ℝ)*B ≤ s.V
  individual : ∀ i ∈ p.all.labels, ∀ c ∈ (p.all.tile i).cells, ((p.all.tile i).atom c).budget ≤ B
  overlap : ∃ f : ι → Fin m, ∀ i ∈ p.all.labels, ∀ j ∈ p.all.labels, p.index i = p.index j →
    p.param i = p.param j → (p.all.tile i).p.x = (p.all.tile j).p.x →
    (p.all.tile i).p.y = (p.all.tile j).p.y → f i = f j → i = j

variable {p} {I : Finset ℕ} {m : ℕ} {B : ℝ} (c : p.Conditions I m B)

include c in
theorem Conditions.fibre (k : Index) (q x y : ℕ) :
    ((p.part k q).same x y).card ≤ m := by
  obtain ⟨f,h⟩ := c.overlap
  rw [← Fintype.card_fin m,← card_univ]
  apply card_le_card_of_injOn f
  · exact fun _ _ => mem_univ _
  intro i hi j hj e
  obtain ⟨a,xa,ya⟩ := mem_filter.mp hi
  obtain ⟨b,xb,yb⟩ := mem_filter.mp hj
  obtain ⟨u,ki,qi⟩ := p.mem a
  obtain ⟨v,kj,qj⟩ := p.mem b
  exact h i u j v (ki.trans kj.symm) (qi.trans qj.symm) (xa.trans xb.symm) (ya.trans yb.symm) e

include c in
theorem Conditions.good : p.Good I := by
  refine ⟨?_,c.support,?_⟩
  · intro i hi
    obtain ⟨_,_,_,_,_,_,h⟩ := c.ranges i hi
    exact h.numbers.link
  intro j _ q _
  refine (p.part j q).valid c.bp c.paid (c.fibre j q) ?_ ?_ ?_
  · exact fun i hi => c.individual i (p.mem hi).1
  · intro i hi r hr
    obtain ⟨e,l,n⟩ := p.mem hi
    obtain ⟨_,_,_,_,_,_,h⟩ := c.ranges i e
    rw [charge,l,n] at h
    exact (p.all.tile i).valid (by positivity) p.limits.hv h hr
  exact fun i hi => c.factor i (p.mem hi).1
end Grouped
open Grouped

end Gap287.G41.Detector
end G41DetectLocal

noncomputable section G41DetectNetwork

/-! Flatten the two signed spectral columns before imposing the
arithmetic constraints on the common level. Empty or identically
zero frequencies can be removed before the estimate. -/
namespace Gap287.G41.Detector
open Erdos287 Erdos287.ClassicalDI ClassicalTransfer
open Finset SpectralProbe PairPrimeMoment DIAverage DIBilinear DIMellin
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3100000

abbrev levels {U V : ℝ} (T W : ℝ) (q : coprimeDyadicPairs U V) :=
  IntervalMean.sourceExchangeLevels (level q : ℝ) T W

structure System {U V : ℝ} (T W : ℝ) (B : coprimeDyadicPairs U V → ℕ → ℂ) where
  pos : 0 < T
  rows : coprimeDyadicPairs U V → ℕ+ → Bundle T
  column : ∀ q, ∀ c ∈ levels T W q, ∀ n ∈ frequencyWindow T, B q n = (rows q c).base n

namespace System
variable {U V T W : ℝ} {B : coprimeDyadicPairs U V → ℕ → ℂ}
    (S : System T W B)

abbrev Addr := Σ q : coprimeDyadicPairs U V, Σ c : ℕ+, (S.rows q c).ι × (S.rows q c).ι

def region : Finset S.Addr :=
  univ.sigma fun q => (levels T W q).sigma fun c =>
    (S.rows q c).labels ×ˢ (S.rows q c).labels

theorem mem {i : S.Addr} (h : i ∈ S.region) :
    i.2.1 ∈ levels T W i.1 ∧ i.2.2.1 ∈ (S.rows i.1 i.2.1).labels ∧
      i.2.2.2 ∈ (S.rows i.1 i.2.1).labels := by
  have e := mem_sigma.mp (mem_sigma.mp h).2
  exact ⟨e.1,mem_product.mp e.2⟩

structure Phases (t ω : ℝ) where
  data : ∀ q c, (S.rows q c).Weights t ω

namespace Phases
variable {S} {t ω : ℝ} (d : Phases S t ω)

def first (i : S.Addr) := Bundle.side (d.data i.1 i.2.1) false i.2.2.1
def last (i : S.Addr) := Bundle.side (d.data i.1 i.2.1) true i.2.2.2
def cost (i : S.Addr) := IntervalMean.unitPhase
    (ω * IntervalMean.testMellinCenter W (level i.1 * i.2.1))
def modulus (i : S.Addr) := level i.1 * i.2.1
local instance (M : ℕ+) : NeZero M.val := ⟨M.pos.ne'⟩

def term (i : S.Addr) := cost (ω:=ω) i *
  panel (modulus i).val (frequencyWindow T) (d.first i).vec (d.last i).vec

theorem supported {i : S.Addr} (h : i ∈ S.region) :
    (d.first i).Supported (frequencyWindow T) ∧ (d.last i).Supported (frequencyWindow T) :=
  ⟨Bundle.side_support _ _ _ (S.mem h).2.1,Bundle.side_support _ _ _ (S.mem h).2.2⟩

theorem expand : ClassicalTransfer.separated T W B t ω = ∑ i ∈ S.region, d.term i := by
  rw [ClassicalTransfer.separated,region,sum_sigma]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_sigma]
  refine sum_congr rfl fun c hc => ?_
  have e : ClassicalTransfer.rectangle (level q * c) T (ClassicalTransfer.twist T t (B q)) ω =
      ClassicalTransfer.rectangle (level q * c) T
        (ClassicalTransfer.twist T t (S.rows q c).base) ω := by
    unfold ClassicalTransfer.rectangle ClassicalTransfer.twist
    refine sum_congr rfl fun n hn => sum_congr rfl fun m hm => ?_
    rw [S.column q c hc n hn,S.column q c hc m hm]
  rw [e,Bundle.rectangular (d.data q c) S.pos,sum_product,mul_sum]
  simp only [mul_sum]
  rfl

def present : Finset S.Addr := S.region.filter fun i => d.term i ≠ 0

theorem trim : ClassicalTransfer.separated T W B t ω = ∑ i ∈ d.present, d.term i := by
  rw [d.expand,present]
  exact (sum_subset (filter_subset _ _) fun i hi ni => by
    by_contra h
    exact ni (mem_filter.mpr ⟨hi,h⟩)).symm

theorem occupied {i : S.Addr} (h : i ∈ d.present) :
    (∃ n : ℕ, T ≤ (n:ℝ) ∧ (d.first i).vec n ≠ 0) ∧
    (∃ n : ℕ, T ≤ (n:ℝ) ∧ (d.last i).vec n ≠ 0) := by
  have e := (mul_ne_zero_iff.mp (mem_filter.mp h).2).2
  obtain ⟨n,hn,p⟩ := exists_ne_zero_of_sum_ne_zero e
  obtain ⟨m,hm,r⟩ := exists_ne_zero_of_sum_ne_zero p
  obtain ⟨g,f⟩ := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp r).1
  exact ⟨⟨n,(frequencyWindow_bounds S.pos.le hn).1,f⟩,⟨m,(frequencyWindow_bounds S.pos.le hm).1,g⟩⟩

abbrev Position := {i // i ∈ d.present}

structure Mark {J A V' : ℝ} (i : d.Position) (r : Tile J A V') : Prop where
  left : r.a = d.first i.val
  right : r.b = d.last i.val
  M : r.a.s.M = (modulus i.val).val
  weight : r.weight = cost (ω:=ω) i.val

theorem Mark.exactTerm {J A V' : ℝ} {d : Phases S t ω}
    {i : d.Position} {r : Tile J A V'} (h : Mark d i r) :
    r.value (frequencyWindow T) = d.term i.val := by
  unfold Tile.value term
  simp only [h.weight,← h.left,← h.right]
  have g {a b : ℕ} [NeZero a] [NeZero b] (p : a = b) (f g : ℕ → ℂ) :
      panel a (frequencyWindow T) f g = panel b (frequencyWindow T) f g := by
    subst b
    rfl
  let : NeZero r.a.s.M := ⟨r.a.s.mp.ne'⟩
  exact congrArg (_ * ·) (g h.M _ _)

theorem unroll {J A V' : ℝ} {r : d.Position → Tile J A V'}
    (h : ∀ i, d.Mark i (r i)) :
    ClassicalTransfer.separated T W B t ω =
      (Batch.mk d.present.attach r).price (frequencyWindow T) := by
  rw [d.trim,Batch.price,← sum_attach d.present d.term]
  exact sum_congr rfl fun i _ => (h i).exactTerm.symm

end Phases
end System
open _root_.Gap287.G41.Detector.System _root_.Gap287.G41.Detector.System.Phases

end Gap287.G41.Detector
end G41DetectNetwork

noncomputable section G41DetectPay

/-! A direct local test for each contribution to the separated trace.
Group the spectrum into blocks without losing signed cancellation
among different parameters in the same block. -/
namespace Gap287.G41.Detector
open Erdos287 Erdos287.ClassicalDI
open Finset SpectralProbe PairPrimeMoment DIAverage DIBilinear DIMellin
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3100000

def length (U t ω : ℝ) := U*(1+|t|)*(1+|ω|)

theorem length_guards {U : ℝ} (hu : 1 ≤ U) (t ω : ℝ) :
    U ≤ length U t ω ∧ 1+|t|+|ω| ≤ length U t ω := by
  have a : U + |t| ≤ U*(1+|t|) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (abs_nonneg t)]
  have b : 1 ≤ U*(1+|t|) := by linarith [abs_nonneg t]
  have h := mul_nonneg (sub_nonneg.mpr b) (abs_nonneg ω)
  unfold length
  constructor <;> nlinarith [abs_nonneg t,abs_nonneg ω]

def tariff (U T : ℝ) := 2*(T * U^4 * U^(67/32:ℝ))

theorem pull {U T : ℝ} (hu : 1 ≤ U) (ht : 0 ≤ T) (t ω : ℝ) :
    2*(T * U^4 * length U t ω ^ (67/32:ℝ)) ≤
      tariff U T * (1+|t|)^(67/32:ℝ) * (1+|ω|)^4 := by
  have u := zero_le_one.trans hu
  rw [length,Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow u (by positivity)]
  have e : (1+|ω|)^(67/32:ℝ) ≤ (1+|ω|)^4 := by
    exact (Real.rpow_le_rpow_of_exponent_le (by simp : 1 ≤ 1+|ω|)
      (show (67/32:ℝ) ≤ (4:ℕ) by norm_num)).trans_eq (Real.rpow_natCast _ 4)
  unfold tariff
  apply le_trans (b := 2 * (T * U^4 * (U^(67/32:ℝ)*(1+|t|)^(67/32:ℝ)*(1+|ω|)^4)))
  · gcongr
  exact le_of_eq (by ring)

namespace System.Phases
variable {U V T W t ω : ℝ} {B : coprimeDyadicPairs U V → ℕ → ℂ}
    {S : System T W B} (d : Phases S t ω)

structure Paid (L : Finset d.Position) (K : ℝ) where
  s : Column.Sizes
  k : ℕ
  x : ℝ
  C : ℝ
  D : ℝ
  m : ℕ
  J : ℝ
  cp : 1 ≤ C
  gain : (s.F:ℝ)*s.B*s.Q^2*s.D^4 ≤ C*s.J^2
  scale : Lattice.Scale s k x
  group : Grouped d.Position s J (length J t ω) (length J t ω)
  labels : group.all.labels = L
  marks : ∀ i ∈ L, d.Mark i (group.all.tile i)
  localFacts : group.Conditions (frequencyWindow T) m D
  bill : tariff J (Lift.price (Lift.dataShape s C cp gain)) ≤ K

variable {d} {L : Finset d.Position} {K : ℝ} (a : d.Paid L K)
include a in
theorem Paid.bound :
    ‖∑ i ∈ L, d.term i.val‖ ≤ K*(1+|t|)^(67/32:ℝ)*(1+|ω|)^4 := by
  have e : ∑ i ∈ L, d.term i.val = a.group.all.price (frequencyWindow T) := by
    rw [Batch.price,a.labels]
    exact sum_congr rfl fun i h => (a.marks i h).exactTerm.symm
  rw [e]
  apply le_trans (a.localFacts.good.bound a.cp a.gain a.scale)
  let R := Lift.dataShape a.s a.C a.cp a.gain
  have p : 0 ≤ Lift.price R := by
    have v := R.vp
    have y := R.tp
    have c := zero_le_one.trans R.cp
    have z := zero_le_one.trans R.zp
    unfold Lift.price
    positivity
  apply le_trans (pull a.group.limits.hu p t ω)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a.bill (by positivity)) (by positivity)

variable (d)

structure Ledger (H : ℝ) where
  ι : Type
  idx : Finset ι
  key : d.Position → ι
  bill : ι → ℝ
  known : ∀ i ∈ d.present.attach, key i ∈ idx
  paid : ∀ j ∈ idx, d.Paid (d.present.attach.filter fun i => key i = j) (bill j)
  total : ∑ j ∈ idx, bill j ≤ H

variable {d} {H : ℝ} (p : d.Ledger H)
include p in
theorem Ledger.bound :
    ‖ClassicalTransfer.separated T W B t ω‖ ≤ H*(1+|t|)^(67/32:ℝ)*(1+|ω|)^4 := by
  rw [d.trim,← sum_attach d.present d.term,← sum_fiberwise_of_maps_to p.known]
  apply le_trans (norm_sum_le _ _)
  apply le_trans (sum_le_sum fun j hj => (p.paid j hj).bound)
  rw [← sum_mul,← sum_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right p.total (by positivity)) (by positivity)

end System.Phases
open System.Phases

end Gap287.G41.Detector
end G41DetectPay

noncomputable section G41DetectPhysical

/-! Apply the geometric estimate to the physical sum. Each nonzero
matrix entry must be represented by its actual determinant data. The
bound uses the classical exceptional exponent, with the full energy. -/
namespace Gap287.G41.Detector
open Erdos287 Erdos287.PairPrimeMoment Erdos287.ClassicalDI.CorrectedBound
open Erdos287.DIAverage Erdos287.DIMellin Finset
open Gap287.Signed ClassicalTransfer
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
attribute [local irreducible] DICutoff.order

theorem physical_block {ε X U V D C T R F E H : ℝ} (r : Ranges ε X U V D C T)
    (hY : 100 * Real.exp 6 ≤ height U V C (30 * X ^ ε * max 1 (V * C / D)) T)
    (hW : 1 ≤ U * V / T * R) (hF : 1 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F)
    (negW : Bool) (B : Table)
    (hE : energy T U V negW B ≤ E) (hH : 0 ≤ H)
    (trace : max 1 (U * V / T) < U * V / T * R →
      ∃ sys : System T (U * V / T * R) (array U V negW B), ∀ t ω : ℝ,
        ∃ d : sys.Phases t ω, Nonempty (d.Ledger H)) :
    ‖physical D C T U V negW B‖ ≤ physicalPrice ε X U V D C T R F E H := by
  apply physical_power r hY hW hF hdiv negW B hE hH (by norm_num : (67/32:ℝ) ≤ 4)
  intro h t ω
  obtain ⟨sys,g⟩ := trace h
  obtain ⟨d,⟨z⟩⟩ := g t ω
  exact z.bound

end Gap287.G41.Detector
end G41DetectPhysical
