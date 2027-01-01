import G41SignedChart
import G41FourierMask

noncomputable section G41DetectPlace

/-! The two vectors meeting at one spectral level.
The common level supplies the same ordered factorisation on both sides,
with no equality assumed between the rotation denominators. -/
namespace Gap287.G41.Detector.Chart
open Erdos287 Erdos287.ClassicalDI ClassicalTransfer
open Finset DIAverage DIMellin TraceSum
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

variable {s : Column.Sizes} {α : ℤ} {L : Chart s.Δ α} {j : ℕ}
  {U V W t ω : ℝ}

structure Params (s : Column.Sizes) (α : ℤ) (L : Chart s.Δ α)
    (Z M N κ : ℝ) : Prop where
  positive : 0 < s.α
  abs : α.natAbs = s.α
  z : 1 ≤ Z
  mp : 0 ≤ M
  np : 0 ≤ N
  kp : 1 ≤ κ
  single : ∀ i ∈ L.set, ∀ k ∈ L.set, (L.row i).u = (L.row k).u →
    (L.row i).v = (L.row k).v → (L.row i).x = (L.row k).x ∧ (L.row i).y = (L.row k).y
  test : ∀ i ∈ L.set, Rect (L.row i).f s.J Z M N
  ranges : ∀ i ∈ L.set, let a := L.row i
    a.q ∈ interval s.Q ∧ a.t ∈ interval s.F ∧ a.d₁ ∈ Icc (s.D^2) (4*s.D^2) ∧ a.d₂ ∈ Icc 1 1
  geometry : ∀ i ∈ L.set, let a := L.row i
    a.x ≤ 2*s.A ∧ a.y ≤ 2*s.A ∧
    (s.A:ℝ) ≤ κ * max (a.x:ℝ) a.y ∧
    s.A^2 * a.x.gcd a.y ≤ a.x*a.y*s.G ∧
    (s.Δ*a.q*a.d₁*a.d₂).Coprime a.x ∧ (s.Δ*a.q*a.d₁*a.d₂).Coprime a.y ∧
    s.Δ*a.q*(s.α*a.t) < min a.x a.y * s.Δ

abbrev Place (L : Chart s.Δ α) (j : ℕ) (U V W t ω : ℝ) :=
  (L.weights j U V W t ω).Position

namespace Place
variable (a : Place (s:=s) L j U V W t ω)

def l : L.ι := a.val.2.2.1
def r : L.ι := a.val.2.2.2
def c : ℕ+ := a.val.2.1
def first := L.row a.l
def last := L.row a.r

theorem inside :
    a.c ∈ levels (Slices.T j) W a.val.1 ∧
    a.l ∈ L.atPair a.val.1.val.val.1 a.val.1.val.val.2 ∧
    a.r ∈ L.atPair a.val.1.val.val.1 a.val.1.val.val.2 :=
  (L.sys j U V W).mem (mem_filter.mp a.property).1

theorem left : a.l ∈ L.set := (mem_filter.mp a.inside.2.1).1
theorem right : a.r ∈ L.set := (mem_filter.mp a.inside.2.2).1

theorem leftLevel :
    a.first.u = a.val.1.val.val.1 ∧ a.first.v = a.val.1.val.val.2 :=
  (mem_filter.mp a.inside.2.1).2

theorem rightLevel :
    a.last.u = a.val.1.val.val.1 ∧ a.last.v = a.val.1.val.val.2 :=
  (mem_filter.mp a.inside.2.2).2

def ind : TraceSum.Index := ⟨a.c.val,a.last.q,a.first.d₁,a.first.d₂,a.last.d₁,a.last.d₂,
   a.first.t,a.last.t⟩

def q : ℕ := a.first.q

variable {Z M N κ : ℝ} (p : Params s α L Z M N κ)

include p in
theorem common : a.first.x = a.last.x ∧ a.first.y = a.last.y :=
  p.single a.l a.left a.r a.right (a.leftLevel.1.trans a.rightLevel.1.symm)
    (a.leftLevel.2.trans a.rightLevel.2.symm)

include p in
theorem index_ok (b : a.c.val ∈ interval s.B) : paired s.B s.Q s.D s.F a.ind :=
  ⟨b,(p.ranges a.r a.right).1,
   (p.ranges a.l a.left).2.2.1,(p.ranges a.l a.left).2.2.2,
   (p.ranges a.r a.right).2.2.1,(p.ranges a.r a.right).2.2.2,
   (p.ranges a.l a.left).2.1,(p.ranges a.r a.right).2.1⟩

include p in
theorem q_ok : a.q ∈ interval s.Q := (p.ranges a.l a.left).1

def signs := (⟨α,α,p.abs,p.abs,p.positive⟩ : Signs s)

def tile : Tile s.J Z (length Z t ω) where
  a := (L.weights j U V W t ω).first a.val
  b := (L.weights j U V W t ω).last a.val
  p := a.first.phaseFrame j a.c
  weight := System.Phases.cost (ω:=ω) a.val
  C := 32*κ
  m₁ := M
  m₂ := N
  m₃ := 10^21
  n₁ := M
  n₂ := N
  n₃ := 10^21
  h := (p.test a.l a.left).modulated (length_guards p.z t ω).2 false
    (a.first.atMod a.c) j
  k := (p.test a.r a.right).modulated (length_guards p.z t ω).2 true
    (a.last.atMod a.c) j

theorem marked : (L.weights j U V W t ω).Mark a (a.tile p) := by
  refine ⟨rfl,rfl,?_,rfl⟩
  change a.first.u * a.first.v * a.c.val = a.val.1.val.val.1 * a.val.1.val.val.2 * a.c.val
  rw [a.leftLevel.1,a.leftLevel.2]

theorem linked (b : a.c.val ∈ interval s.B) :
    Link ((signs p).box (length Z t ω) a.ind a.q)
      (a.tile p).p (a.tile p).a (a.tile p).b := by
  obtain ⟨_,hb,hm,hn,hr,hs⟩ :=
    (signs p).visible (length Z t ω) (a.index_ok p b) (a.q_ok p)
  refine ⟨a.first.here _ _ _ _,?_,hb,?_,?_,hr,hs⟩
  · obtain ⟨u,v⟩ := a.common p
    change ((a.last.unitData j a.c).applyPhase _ _).Here (a.first.phaseFrame j a.c)
    rw [show a.first.phaseFrame j a.c = a.last.phaseFrame j a.c by
      simp only [Line.phaseFrame,u,v]]
    exact a.last.here _ _ _ _
  · exact hm.trans (mul_assoc ..)
  exact hn.trans (mul_assoc ..)

end Place
open Gap287.G41.Detector.Chart.Place

end Gap287.G41.Detector.Chart
end G41DetectPlace

noncomputable section G41DetectGeometry

/-! The dyadic hypotheses seen by the lattice theorem follow
at the original signed rows. A nonzero term gives an occupied
position on both sides of the trace. -/
namespace Gap287.G41.Detector.Chart
open Erdos287 Erdos287.ClassicalDI ClassicalTransfer
open Finset DIAverage DIMellin TraceSum
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000

variable {s : Column.Sizes} {α : ℤ} {L : Chart s.Δ α} {j : ℕ}
  {U V W t ω Z M N κ G : ℝ}

structure Radii (s : Column.Sizes) (j : ℕ) (G : ℝ) : Prop where
  gp : 0 < G
  bounds : let r := Shift.ratio s.α s.F s.A s.J G s.D (Slices.T j)
    max 1 r ≤ s.R ∧ (s.R:ℝ) ≤ 2 * max 1 r

variable (p : Params s α L Z M N κ) (g : Radii s j G)
    (gc : ∀ i ∈ L.set, let a := L.row i
      G ≤ (a.x.gcd a.y:ℝ) ∧ (a.x.gcd a.y:ℝ) ≤ 4*G)

include p g gc in
theorem rowDyad {i : L.ι} (h : i ∈ L.set) (c : ℕ+) (b : Bool) (w : Weight) :
    let a := L.row i
    Shift.Dyadic (a.phaseFrame j c) (((a.unitData j c).applyPhase b w).rowAt 0 0)
      s.α s.F s.A G s.D κ := by
  have g₁ := p.geometry i h
  obtain ⟨_,h₁,h₂,h₃⟩ := p.ranges i h
  simp only [interval,mem_Icc] at h₁ h₂ h₃
  have hi : max (L.row i).x (L.row i).y ≤ 2*s.A := max_le g₁.1 g₁.2.1
  have lo : s.D^2 ≤ (L.row i).d₁*(L.row i).d₂ := by
    simpa using Nat.mul_le_mul h₂.1 h₃.1
  have up : (L.row i).d₁*(L.row i).d₂ ≤ 4*s.D^2 :=
    by simpa using Nat.mul_le_mul h₂.2 h₃.2
  refine ⟨by positivity,Nat.cast_pos.mpr s.fp,Nat.cast_pos.mpr s.ap,g.gp,
    Nat.cast_pos.mpr s.dp,p.kp,g₁.2.2.1,?_,?_,gc i h,?_⟩
  · change max ((L.row i).x:ℝ) (L.row i).y ≤ 2*s.A
    exact_mod_cast hi
  · change _ ≤ |((α*((L.row i).t:ℤ):ℤ):ℝ)| ∧ _
    have e : |((α*((L.row i).t:ℤ):ℤ):ℝ)| = (s.α:ℝ)*(L.row i).t := by
      rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast,Int.natAbs_mul,p.abs,Int.natAbs_natCast,Nat.cast_mul]
    constructor
    · rw [e]; exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h₁.1) (by positivity)
    change |((α*((L.row i).t:ℤ):ℤ):ℝ)| ≤ _
    rw [e]
    exact_mod_cast (Nat.mul_le_mul_left s.α h₁.2).trans_eq
      (show s.α*(2*s.F) = 2*(s.α*s.F) by ring)
  change _ ≤ (((L.row i).d₁*(L.row i).d₂:ℕ):ℝ) ∧ (((L.row i).d₁*(L.row i).d₂:ℕ):ℝ) ≤ _
  exact_mod_cast And.intro lo up

namespace Place
variable (a : Place (s:=s) L j U V W t ω)

theorem legal (b : a.c.val ∈ interval s.B) :
    (a.tile p).Arithmetic ((signs p).box (length Z t ω) a.ind a.q) := by
  obtain ⟨ha,hb,hm,hn,hr,hs⟩ :=
    (signs p).visible (length Z t ω) (a.index_ok p b) (a.q_ok p)
  obtain ⟨x,y,_,_,cx,cy,z⟩ := p.geometry a.l a.left
  obtain ⟨_,_,_,_,_,dy,w⟩ := p.geometry a.r a.right
  obtain ⟨e,f⟩ := a.common p
  refine ⟨a.linked p b,by rw [ha];exact x,by rw [ha];exact y,?_,?_,?_⟩
  · rw [hm]
    exact ⟨cx,cy⟩
  · rw [hn]
    change Nat.Coprime _ a.first.y
    rw [f]
    exact dy
  rw [hr,hs,Signs.absLeft,Signs.absRight,hb]
  have ez : s.Δ ≤ s.Δ*a.ind.b := Nat.le_mul_of_pos_right _ a.c.pos
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_left _ ez)
  exact max_lt z (show _ < min a.first.x a.first.y * s.Δ by rw [e,f];exact w)

include g gc in
theorem ready (b : a.c.val ∈ interval s.B) :
    (a.tile p).Range ((signs p).box (length Z t ω) a.ind a.q) s.R s.α s.F s.A G s.D κ := by
  have live := (L.weights j U V W t ω).occupied a.property
  refine ⟨a.legal p b,⟨(p.test a.l a.left).lo,(p.test a.l a.left).hi,live.1⟩,
    ⟨(p.test a.r a.right).lo,(p.test a.r a.right).hi,live.2⟩,
    rowDyad p g gc a.left a.c false (Slices.weigh j false t ω),?_,g.bounds.1,g.bounds.2,rfl⟩
  have h := rowDyad p g gc a.right a.c true (Slices.weigh j true t ω)
  have he : a.first.phaseFrame j a.c = a.last.phaseFrame j a.c := by
    simp only [Line.phaseFrame,(a.common p).1,(a.common p).2]
  change Shift.Dyadic (a.first.phaseFrame j a.c) ((a.tile p).b.rowAt 0 0) _ _ _ _ _ _
  rw [he]
  exact h

def limit (M N κ : ℝ) := 1024 * (M*N*10^21) * (M*N*10^21) * (32*κ)^2

theorem cap (r : Coord) :
    ((a.tile p).atom r).budget = limit M N κ := by
  have e : ‖(a.tile p).weight‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  change ‖(a.tile p).weight‖ * limit M N κ = _
  rw [e,one_mul]

end Place
open Gap287.G41.Detector.Chart.Place

end Gap287.G41.Detector.Chart
end G41DetectGeometry

noncomputable section G41DetectCollision

/-! A level fixes both coefficient indices before the second copy is
introduced. For fixed x,y the remaining choices of the two splittings
and of the two levels are bounded by divisor counts. -/
namespace Gap287.G41.Detector
open Finset TraceSum
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000

namespace Line
variable {Δ : ℕ} {α : ℤ} (a b : Line Δ α)

def code := (a.left,a.right,a.u,a.v)
def universeAt (Δ x y : ℕ) := x.divisors ×ˢ y.divisors ×ˢ
  (Δ*x*y).divisors ×ˢ (Δ*x*y).divisors

theorem membership : a.code ∈ universeAt Δ a.x a.y := by
  have d : a.u*a.v ∣ Δ*a.x*a.y := ⟨_,a.eq.symm.trans (mul_comm ..)⟩
  have n := (Nat.mul_pos (Nat.mul_pos a.hp a.xp) a.yp).ne'
  simp only [code,universeAt,mem_product,Nat.mem_divisors]
  exact ⟨⟨a.ldiv,a.xp.ne'⟩,⟨a.rdiv,a.yp.ne'⟩,
    ⟨(dvd_mul_right ..).trans d,n⟩,⟨(dvd_mul_left ..).trans d,n⟩⟩

def order := Norm.rank (universeAt Δ a.x a.y) a.code

structure Small (τ : ℕ) : Prop where
  left : a.x.divisors.card ≤ τ
  right : a.y.divisors.card ≤ τ
  full : (Δ*a.x*a.y).divisors.card ≤ τ

theorem lt {τ : ℕ} (h : a.Small τ) : a.order < τ^4 := by
  apply (Norm.ordinal a.membership).trans_le
  simp only [universeAt,card_product]
  calc
    _ ≤ τ*(τ*(τ*τ)) :=
      Nat.mul_le_mul h.left (Nat.mul_le_mul h.right (Nat.mul_le_mul h.full h.full))
    _ = _ := by ring

theorem same (hx : a.x = b.x) (hy : a.y = b.y) (hq : a.q = b.q) (ht : a.t = b.t)
    (hd : a.d₁ = b.d₁) (he : a.d₂ = b.d₂) (e : a.order = b.order) :
    a.raw 0 0 = b.raw 0 0 := by
  have t := a.membership
  rw [hx,hy] at t
  unfold order at e
  rw [hx,hy] at e
  have f := Norm.faithful t b.membership e
  simp only [code,Prod.mk.injEq] at f
  simp only [raw,product,tri,hx,hy,hq,ht,hd,he,f.1,f.2.1,f.2.2.1,f.2.2.2]
end Line

namespace Chart
variable {s : Column.Sizes} {α : ℤ} {L : Chart s.Δ α} {j : ℕ}
  {U V W t ω Z M N κ : ℝ} {τ m : ℕ}

def factors (L : Chart s.Δ α) (τ : ℕ) := ∀ i ∈ L.set, (L.row i).Small τ
abbrev PriceTag (τ m : ℕ) := Fin (τ^4) × Fin m

theorem encode (u : factors (s:=s) L τ) (v : L.Multiplicity m) :
    ∃ f : {i // i ∈ L.set} → PriceTag τ m, ∀ i h k d,
       let a := L.row i
       let b := L.row k
       a.x = b.x → a.y = b.y → a.q = b.q → a.t = b.t → a.d₁ = b.d₁ → a.d₂ = b.d₂ →
       f ⟨i,h⟩ = f ⟨k,d⟩ → i = k := by
  obtain ⟨g,hg⟩ := v
  refine ⟨fun i => (⟨_,(L.row i.val).lt (u i.val i.property)⟩,g i.val),?_⟩
  intro i h k d a b x y q w r z eq
  exact hg i h k d (a.same b x y q w r z (congrArg (fun j => j.1.val) eq))
    (congrArg Prod.snd eq)

namespace Place
variable (a b : Place (s:=s) L j U V W t ω)

theorem ext (f : a.l = b.l) (h : a.r = b.r) (c : a.c = b.c) : a = b := by
  have q : a.val.1 = b.val.1 := by
    apply Subtype.ext
    apply Subtype.ext
    have hi := a.leftLevel
    have hj := b.leftLevel
    rw [show a.first = b.first by rw [first,first,f]] at hi
    exact Prod.ext (hi.1.symm.trans hj.1) (hi.2.symm.trans hj.2)
  apply Subtype.ext
  change (Sigma.mk a.val.1 (Sigma.mk a.c (a.l,a.r)) :
    (L.sys j U V W).Addr) = Sigma.mk b.val.1 (Sigma.mk b.c (b.l,b.r))
  rw [q,f,h,c]

def bill (τ m : ℕ) := (τ^4*m)^2

def key (g : {i // i ∈ L.set} → PriceTag τ m) : Fin (bill τ m) :=
  Fintype.equivFinOfCardEq (by simp [PriceTag,bill,sq] :
    Fintype.card (PriceTag τ m × PriceTag τ m) = bill τ m)
      (g ⟨a.l,a.left⟩,g ⟨a.r,a.right⟩)

theorem invoice (g : {i // i ∈ L.set} → PriceTag τ m)
    (h : a.key g = b.key g) :
    g ⟨a.l,a.left⟩ = g ⟨b.l,b.left⟩ ∧ g ⟨a.r,a.right⟩ = g ⟨b.r,b.right⟩ :=
  Prod.mk.inj ((Fintype.equivFinOfCardEq _).injective h)

end Place
open Gap287.G41.Detector.Chart.Place

variable (p : Params s α L Z M N κ)

include p in
theorem collision (u : factors (s:=s) L τ) (v : L.Multiplicity m)
    (j : ℕ) (U V W t ω : ℝ) :
    ∃ f : Place (s:=s) L j U V W t ω → Fin (bill τ m),
      ∀ a b : Place (s:=s) L j U V W t ω, a.ind = b.ind → a.q = b.q → a.first.x = b.first.x → a.first.y = b.first.y →
        f a = f b → a = b := by
  obtain ⟨g,h⟩ := encode u v
  refine ⟨fun a => a.key g,?_⟩
  intro a b e q x y f
  have z := a.invoice b g f
  apply a.ext b
  · exact h a.l a.left b.l b.left x y q (congrArg TraceSum.Index.t e)
      (congrArg TraceSum.Index.d₁ e) (congrArg TraceSum.Index.d₂ e) z.1
  · exact h a.r a.right b.r b.right
      ((a.common p).1.symm.trans (x.trans (b.common p).1))
      ((a.common p).2.symm.trans (y.trans (b.common p).2))
      (congrArg TraceSum.Index.q' e) (congrArg TraceSum.Index.t' e)
      (congrArg TraceSum.Index.d₃ e) (congrArg TraceSum.Index.d₄ e) z.2
  exact Subtype.ext (congrArg TraceSum.Index.b e)

end Chart
open Chart Chart.Place

end Gap287.G41.Detector
end G41DetectCollision

noncomputable section G41DetectFit

/-! Bound a common group of geometric multipliers using one
parameter budget. The nonzero coefficients determine their own
occupied row. -/
namespace Gap287.G41.Detector.Chart
open Finset Gap287.G41.Detector.Chart.Place
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

variable {s : Column.Sizes} {α : ℤ} {L : Chart s.Δ α} {j : ℕ}
    {U V W t ω Z M N κ G : ℝ} {τ m : ℕ}
    (p : Params s α L Z M N κ) (g : Radii s j G)

structure Fit (s : Column.Sizes) (α : ℤ) (L : Chart s.Δ α)
    (G M N κ : ℝ) (τ m : ℕ) : Prop where
  z : 64 ≤ s.Z
  div : factors (s:=s) L τ
  mult : L.Multiplicity m
  gc : ∀ i ∈ L.set, let a := L.row i
      G ≤ (a.x.gcd a.y:ℝ) ∧ (a.x.gcd a.y:ℝ) ≤ 4*G
  amount : (bill τ m:ℝ)*limit M N κ ≤ s.V

variable (f : Fit s α L G M N κ τ m)
    (P : Finset (Place (s:=s) L j U V W t ω))
    (b : ∀ i ∈ P, i.c.val ∈ TraceSum.interval s.B)

def collect (b : ∀ i ∈ P, i.c.val ∈ TraceSum.interval s.B) :
    Grouped (Place (s:=s) L j U V W t ω) s Z (length Z t ω) (length Z t ω) :=
  let e := length_guards p.z t ω
  (signs p).group (length Z t ω) P Place.ind Place.q
    ⟨f.z,p.z,(zero_lt_one.trans_le p.z).trans_le e.1,e.1,le_rfl⟩
    (fun a => a.tile p) (fun i hi => i.index_ok p (b i hi)) (fun i _ => i.q_ok p)

include g in
theorem checks :
    (collect p f P b).Conditions (Erdos287.DIMellin.frequencyWindow (Slices.T j))
      (bill τ m) (limit M N κ) := by
  have m₀ := p.mp
  have n₀ := p.np
  refine ⟨?_,?_,?_,by unfold limit; positivity,f.amount,?_,?_⟩
  · intro i _
    exact (L.weights j U V W t ω).supported (mem_filter.mp i.property).1
  · intro i hi
    exact ⟨s.α,s.F,s.A,G,s.D,κ,Place.ready p g f.gc i (b i hi)⟩
  · intro i _
    exact (p.geometry i.l i.left).2.2.2.1
  · intro i _ c _
    exact (Place.cap p i c).le
  obtain ⟨a,h⟩ := collision p f.div f.mult j U V W t ω
  exact ⟨a,fun i _ k _ => h i k⟩

def payout (s : Column.Sizes) (Z C : ℝ) (cp : 1 ≤ C)
    (gain : (s.F:ℝ)*s.B*s.Q^2*s.D^4 ≤ C*s.J^2) :=
  tariff Z (Lift.price (Lift.dataShape s C cp gain))

def grouped {x C : ℝ} {k : ℕ}
    (p : Params s α L Z M N κ) (g : Radii s j G) (f : Fit s α L G M N κ τ m)
    (b : ∀ i ∈ P, i.c.val ∈ TraceSum.interval s.B)
    (cp : 1 ≤ C) (gain : (s.F:ℝ)*s.B*s.Q^2*s.D^4 ≤ C*s.J^2) (y : Lattice.Scale s k x) :
    (L.weights j U V W t ω).Paid P (payout s Z C cp gain) where
  s := s
  k := k
  x := x
  C := C
  D := limit M N κ
  m := bill τ m
  J := Z
  cp := cp
  gain := gain
  scale := y
  group := collect p f P b
  labels := rfl
  marks := fun i _ => Place.marked i p
  localFacts := checks p g f P b
  bill := le_rfl

end Gap287.G41.Detector.Chart
end G41DetectFit
