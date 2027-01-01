import G41FourierTile
import G41ClassicalFourier
import G41DivisorDensity

noncomputable section G41DetectMellin

/-! Bring both Mellin characters into the smooth output window,
before opening any of the determinant congruences. -/
namespace Gap287.G41.Detector
open Erdos287 Erdos287.ClassicalDI
open Finset MeasureTheory SpectralProbe PairPrimeMoment DIAverage DIBilinear DIMellin
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3100000

def flip (b : Bool) (z : ℂ) : ℂ := if b then star z else z

theorem flip_mul (b : Bool) (z u : ℂ) : flip b (z*u) = flip b z * flip b u := by
  cases b <;> simp [flip]

theorem flip_zero (b : Bool) : flip b 0 = 0 := by simp [flip]

theorem flip_sum {α : Type} (b : Bool) (S : Finset α) (z : α → ℂ) :
    flip b (∑ i ∈ S, z i) = ∑ i ∈ S, flip b (z i) := by
  cases b <;> simp [flip]

def phase (b : Bool) (Q t ω r : ℝ) :=
  flip b (geometricMellinPhase t r) * IntervalMean.logPhase (ω / 2) (r*Q)

def component (b : Bool) (Q t ω : ℝ) (c : ℕ → ℂ) (n : ℕ) :=
  flip b (ClassicalTransfer.twist Q t c n) * IntervalMean.logPhase (ω / 2) n

def rectangleSide (b : Bool) (R : Rectangle) : Rectangle :=
  ⟨R.I,R.K,fun h => flip b (R.f h),fun h => flip b (R.g h)⟩

namespace Data
variable (d : Data) (b : Bool) (w : Weight) (t ω : ℝ)

def Used : Prop := ∀ r, w.W r = flip b (d.w.W r) * phase b d.T t ω r

def applyPhase : Data := ⟨d.s,rectangleSide b d.B,w,d.T⟩

theorem row_phase (h : d.Used b w t ω) (u v : ℤ) :
    (d.applyPhase b w).row u v =
      flip b (d.row u v) * phase b d.T t ω (d.s.output u v / d.T) := by
  simp only [row,applyPhase,rectangleSide,h _,flip_mul]
  ring

theorem support_phase {I : Finset ℕ} (h : d.Used b w t ω) (s : d.Supported I) :
    (d.applyPhase b w).Supported I := by
  intro u hu v hv p a
  apply s u hu v hv p
  intro z
  apply a
  rw [row_phase d b w t ω h,z,flip_zero,zero_mul]

theorem vec_phase (h : d.Used b w t ω) (ht : 0 < d.T) (n : ℕ) :
    (d.applyPhase b w).vec n = component b d.T t ω d.vec n := by
  have idn : component b d.T t ω d.vec n = flip b (d.vec n) * phase b d.T t ω (n/d.T) := by
    unfold component ClassicalTransfer.twist phase
    rw [flip_mul,div_mul_cancel₀ _ ht.ne',mul_assoc]
  rw [idn,vec,vec]
  simp only [flip_sum,sum_mul]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  change (if d.s.active u v ∧ d.s.output u v = (n:ℤ) then
    (d.applyPhase b w).row u v else 0) = _
  split
  · rename_i z
    rw [row_phase d b w t ω h,z.2,Int.cast_natCast]
  rw [flip_zero,zero_mul]

end Data

open _root_.Gap287.G41.Detector.Data

structure Bundle (T : ℝ) where
  ι : Type
  labels : Finset ι
  data : ι → Data
  size : ∀ i, (data i).T = T
  support : ∀ i ∈ labels, (data i).Supported (frequencyWindow T)

namespace Bundle
variable {T : ℝ} (P : Bundle T)

def base (n : ℕ) := ∑ i ∈ P.labels, (P.data i).vec n

structure Weights (t ω : ℝ) where
  w : Bool → P.ι → Weight
  h : ∀ b i, (P.data i).Used b (w b i) t ω

variable {P} {t ω : ℝ} (w : P.Weights t ω)

def side (b : Bool) (i : P.ι) := (P.data i).applyPhase b (w.w b i)

theorem side_support (b : Bool) (i : P.ι) (hi : i ∈ P.labels) :
    (side w b i).Supported (frequencyWindow T) :=
  (P.data i).support_phase b _ t ω (w.h b i) (P.support i hi)

theorem components (ht : 0 < T) (b : Bool) (n : ℕ) :
    component b T t ω P.base n = ∑ i ∈ P.labels, (side w b i).vec n := by
  have each (i : P.ι) : (side w b i).vec n = component b T t ω (P.data i).vec n := by
    have e := (P.data i).vec_phase b _ t ω (w.h b i) (by rw [P.size]; exact ht) n
    rw [P.size] at e
    exact e
  simp only [each,component,ClassicalTransfer.twist,base,sum_mul,flip_sum]

local instance (M : ℕ+) : NeZero M.val := ⟨M.pos.ne'⟩

theorem rectangular (ht : 0 < T) (M : ℕ+) :
    ClassicalTransfer.rectangle M T (ClassicalTransfer.twist T t P.base) ω =
      ∑ i ∈ P.labels, ∑ j ∈ P.labels,
        panel M.val (frequencyWindow T) (side w false i).vec (side w true j).vec := by
  change (∑ n ∈ frequencyWindow T, ∑ m ∈ frequencyWindow T,
    component true T t ω P.base m * component false T t ω P.base n *
      positiveKloostermanCoefficient M n m) = _
  simp_rw [components w ht true,components w ht false]
  unfold panel
  conv_rhs =>
    enter [2,i]
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  conv_rhs =>
    enter [2,i]
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_mul_sum,sum_mul]
  simp_rw [sum_mul]
  rw [sum_comm]
  rfl
end Bundle
open _root_.Gap287.G41.Detector.Bundle

end Gap287.G41.Detector
end G41DetectMellin

noncomputable section G41DetectTile

/-! Index the two detection sums and the common Kloosterman unit
by their canonical integer representatives. -/
namespace Gap287.G41.Detector
open Finset
open scoped Classical
set_option maxHeartbeats 2600000

structure Coord where
  z : ℕ
  w : ℕ
  i : ℕ
  j : ℕ
  deriving DecidableEq

namespace Coord
variable {M m n : ℕ} [NeZero M] [NeZero m] [NeZero n]

abbrev Domain (M m n : ℕ) := (ZMod M)ˣ × ZMod m × ZMod n

def key (u : Domain M m n) : Coord :=
  ⟨(u.1:ZMod M).val,(↑u.1⁻¹:ZMod M).val,u.2.1.val,u.2.2.val⟩

theorem inj : Function.Injective (key (M:=M) (m:=m) (n:=n)) := by
  intro p q h
  have e : ∀ (k : ℕ) [NeZero k], Function.Injective (@ZMod.val k) := by
    intro k hk x y eq
    simpa only [ZMod.natCast_zmod_val] using congrArg (fun z : ℕ => (z:ZMod k)) eq
  apply Prod.ext
  · exact Units.ext (e M (congrArg Coord.z h))
  exact Prod.ext (e m (congrArg Coord.i h)) (e n (congrArg Coord.j h))

def all (M m n : ℕ) [NeZero M] [NeZero m] [NeZero n] :=
  (univ : Finset (Domain M m n)).image key

theorem sum_all (f : Coord → ℂ) :
    ∑ k ∈ all M m n, f k =
      ∑ u : (ZMod M)ˣ, ∑ i : ZMod m, ∑ j : ZMod n,
        f ⟨(u:ZMod M).val,(↑u⁻¹:ZMod M).val,i.val,j.val⟩ := by
  rw [all,sum_image inj.injOn]
  simp only [Fintype.sum_prod_type,key]

theorem bounds {k : Coord} (h : k ∈ all M m n) :
    k.z < M ∧ k.w < M ∧ k.z*k.w ≡ 1 [MOD M] ∧ k.i < m ∧ k.j < n := by
  obtain ⟨p,_,rfl⟩ := mem_image.mp h
  refine ⟨ZMod.val_lt _,ZMod.val_lt _,?_,ZMod.val_lt _,ZMod.val_lt _⟩
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  simp [key]
end Coord
open Coord

structure Tile (J U V : ℝ) where
  a : Data
  b : Data
  p : Shift.Frame
  weight : ℂ
  C : ℝ
  m₁ : ℝ
  m₂ : ℝ
  m₃ : ℝ
  n₁ : ℝ
  n₂ : ℝ
  n₃ : ℝ
  h : a.Regular J U V m₁ m₂ m₃
  k : b.Regular J U V n₁ n₂ n₃

namespace Tile
variable {J U V : ℝ} (d : Tile J U V)

local instance aM : NeZero d.a.s.M := ⟨d.a.s.mp.ne'⟩
local instance aDen : NeZero (d.a.s.q*d.a.s.D) := ⟨(Nat.mul_pos d.a.s.qp d.a.s.dp).ne'⟩
local instance bDen : NeZero (d.b.s.q*d.b.s.D) := ⟨(Nat.mul_pos d.b.s.qp d.b.s.dp).ne'⟩

def cells := Coord.all d.a.s.M (d.a.s.q*d.a.s.D) (d.b.s.q*d.b.s.D)

def atom (r : Coord) := pack d.p d.h d.k d.C d.weight r.z r.w r.i r.j

def value (I : Finset ℕ) := d.weight * panel d.a.s.M I d.a.vec d.b.vec

theorem amount {I : Finset ℕ} {box : Trace.Box}
    (s : Link box d.p d.a d.b) (u : d.a.Supported I) (v : d.b.Supported I) :
    d.value I = ∑ r ∈ d.cells, (d.atom r).value box := by
  have mb : d.b.s.M = d.a.s.M := by
    rw [← d.b.s.actual,← d.a.s.actual,← s.left.x,← s.left.y,← s.left.b,
      ← s.right.x,← s.right.y,← s.right.b]
  rw [value,genuine d.h d.k s rfl mb u v d.C,cells,Coord.sum_all]
  exact sum_congr (by ext; simp) (fun _ _ => rfl)

structure Arithmetic (box : Trace.Box) : Prop where
  link : Link box d.p d.a d.b
  x : d.p.x ≤ box.A
  y : d.p.y ≤ box.A
  left : box.m.Coprime d.p.x ∧ box.m.Coprime d.p.y
  right : box.n.Coprime d.p.y
  small : max box.r.natAbs box.s.natAbs < min d.p.x d.p.y * box.b

theorem legal {box : Trace.Box} (h : d.Arithmetic box) {r : Coord} (s : r ∈ d.cells) :
    Lattice.Legal box ((d.atom r).code ((0,0),(0,0))) := by
  obtain ⟨z,w,e,i,j⟩ := Coord.bounds s
  have g : Trace.level d.p.x d.p.y box.b = d.a.s.M := by
    rw [h.link.base,h.link.left.x,h.link.left.y,h.link.left.b,d.a.s.actual]
  have u : 0 < d.p.x := h.link.left.x.symm ▸ d.a.s.xp
  have v : 0 < d.p.y := h.link.left.y.symm ▸ d.a.s.yp
  refine ⟨⟨u,h.x⟩,⟨v,h.y⟩,?_,?_,?_,?_,?_,h.left,h.right,h.small⟩
  · exact (show r.z < Trace.level d.p.x d.p.y box.b from g.symm ▸ z)
  · exact (show r.w < Trace.level d.p.x d.p.y box.b from g.symm ▸ w)
  · change r.z*r.w ≡ 1 [MOD Trace.level d.p.x d.p.y box.b]
    rw [g]; exact e
  · rw [h.link.first]; exact i
  · rw [h.link.second]; exact j

def read (r : Lattice.Raw) : Coord := ⟨r.z,r.w,r.i,r.j⟩

theorem project (r : Coord) (a : Shift.Position) :
    read ((d.atom r).code a) = r := rfl

theorem unique {r : Lattice.Raw} {c : Coord} (h : (d.atom c).pays r) :
    read r = c := (congrArg read h.symm).trans (d.project c _)
end Tile
open Tile

end Gap287.G41.Detector
end G41DetectTile

noncomputable section G41DetectBatch

/-! From physical rectangles, with possible repeated factorizations,
to a single indexed family. Only collisions in the two vertex factors
are charged. Units and rotation variables cost no multiplicity. -/
namespace Gap287.G41.Detector
open Finset
open scoped Classical
set_option maxHeartbeats 3200000

structure Batch (ι : Type) (J U V : ℝ) where
  labels : Finset ι
  tile : ι → Tile J U V

namespace Batch
variable {ι : Type} {J U V : ℝ} (b : Batch ι J U V)

def family : Shift.Family (Σ _ : ι, Coord) J U V where
  labels := b.labels.sigma (fun i => (b.tile i).cells)
  atom := fun p => (b.tile p.1).atom p.2

def price (I : Finset ℕ) := ∑ i ∈ b.labels, (b.tile i).value I

theorem amount {box : Trace.Box} {I : Finset ℕ}
    (h : ∀ i ∈ b.labels, Link box (b.tile i).p (b.tile i).a (b.tile i).b)
    (l : ∀ i ∈ b.labels, (b.tile i).a.Supported I)
    (r : ∀ i ∈ b.labels, (b.tile i).b.Supported I) :
    b.price I = b.family.amount box := by
  rw [Shift.Family.amount,family,price]
  dsimp only
  rw [sum_sigma]
  exact sum_congr rfl fun i hi => (b.tile i).amount (h i hi) (l i hi) (r i hi)

def same (x y : ℕ) :=
  b.labels.filter fun i => (b.tile i).p.x = x ∧ (b.tile i).p.y = y

def owes (r : Lattice.Raw) :=
  b.family.labels.filter fun i => (b.family.atom i).pays r

theorem recorded {r : Lattice.Raw} {i : Σ _ : ι, Coord} (h : i ∈ b.owes r) :
    i.1 ∈ b.same r.x r.y ∧ Tile.read r = i.2 := by
  obtain ⟨hi,e⟩ := mem_filter.mp h
  have h₁ := (mem_sigma.mp hi).1
  exact ⟨mem_filter.mpr ⟨h₁,congrArg Lattice.Raw.x e,congrArg Lattice.Raw.y e⟩,
    (b.tile i.1).unique e⟩

theorem fibre (r : Lattice.Raw) : (b.owes r).card ≤ (b.same r.x r.y).card := by
  refine card_le_card_of_injOn (fun i => i.1) (fun i hi => (b.recorded hi).1) ?_
  rintro ⟨i,c⟩ hi ⟨k,d⟩ hk e
  change i = k at e
  subst k
  have z : c = d := (b.recorded hi).2.symm.trans (b.recorded hk).2
  rw [z]

theorem count {m : ℕ} {B : ℝ} (hb : 0 ≤ B)
    (mult : ∀ x y, (b.same x y).card ≤ m)
    (cost : ∀ i ∈ b.labels, ∀ c ∈ (b.tile i).cells, ((b.tile i).atom c).budget ≤ B)
    (r : Lattice.Raw) :
    b.family.preimage r ≤ m * B := by
  apply b.family.capOfCard hb (fun s => (b.fibre s).trans (mult ..)) _ r
  intro i hi
  exact cost i.1 (mem_sigma.mp hi).1 i.2 (mem_sigma.mp hi).2

theorem valid {m A G R : ℕ} {B Q : ℝ} {box : Trace.Box}
    (hb : 0 ≤ B) (h : (m:ℝ) * B ≤ Q)
    (mult : ∀ x y, (b.same x y).card ≤ m)
    (cost : ∀ i ∈ b.labels, ∀ c ∈ (b.tile i).cells, ((b.tile i).atom c).budget ≤ B)
    (fits : ∀ i ∈ b.labels, ∀ c ∈ (b.tile i).cells, ((b.tile i).atom c).Valid box R)
    (factor : ∀ i ∈ b.labels, let p := (b.tile i).p
       A^2 * p.x.gcd p.y ≤ p.x * p.y * G) :
    b.family.Valid box A R G Q := by
  refine ⟨?_,?_,fun r => (b.count hb mult cost r).trans h⟩
  · intro i hi
    exact fits i.1 (mem_sigma.mp hi).1 i.2 (mem_sigma.mp hi).2
  intro i hi
  exact factor i.1 (mem_sigma.mp hi).1
end Batch
open Batch

end Gap287.G41.Detector
end G41DetectBatch

noncomputable section G41DetectSupport

/-! Keep only nonzero frequency vectors. Their own determinant
positions pay for the lower support bound at either cusp. -/
namespace Gap287.G41.Detector
open Finset Shift
open scoped Classical
set_option maxHeartbeats 2900000

namespace Data
variable {d : Data} {J : ℝ} {p : Frame}

structure Live (d : Data) (J : ℝ) : Prop where
  height : ∀ h ∈ d.B.I, |(h:ℝ)| ≤ 2*J
  height' : ∀ l ∈ d.B.K, |(l:ℝ)| ≤ 2*J
  witness : ∃ n : ℕ, d.T ≤ (n:ℝ) ∧ d.vec n ≠ 0

theorem Live.occupied (s : Live d J) (h : d.Here p) (z i : ℕ) :
    Occupied p (d.rowAt z i) J := by
  obtain ⟨n,hn,w⟩ := s.witness
  obtain ⟨a,ha,e⟩ := exists_ne_zero_of_sum_ne_zero w
  obtain ⟨b,hb,f⟩ := exists_ne_zero_of_sum_ne_zero e
  have u : d.s.active a b ∧ d.s.output a b = (n:ℤ) := by
    by_contra h₁
    exact f (ite_eq_right h₁)
  refine Data.occupied h (s.height a ha) (s.height' b hb) u.1 ?_ z i
  have tp : 0 < d.T := h.t ▸ p.tp
  rw [u.2,Int.cast_natCast]
  exact (one_le_div tp |>.mpr hn).trans (le_abs_self _)

theorem sameDyadic {α F A G D κ : ℝ} {i j : ℕ}
    (h : Dyadic p (d.rowAt 0 0) α F A G D κ) :
    Dyadic p (d.rowAt i j) α F A G D κ :=
  ⟨h.ap,h.fp,h.xp,h.gp,h.dp,h.kp,h.low,h.high,h.coeff,h.shared,h.aux⟩
end Data

namespace Tile
variable {J U V α F A G D κ : ℝ} {box : Trace.Box} {R : ℕ}
  (d : Tile J U V)

structure Range (box : Trace.Box) (R : ℕ) (α F A G D κ : ℝ) : Prop where
  numbers : d.Arithmetic box
  liveA : d.a.Live J
  liveB : d.b.Live J
  scaleA : Dyadic d.p (d.a.rowAt 0 0) α F A G D κ
  scaleB : Dyadic d.p (d.b.rowAt 0 0) α F A G D κ
  lo : max 1 (ratio α F A J G D d.p.T) ≤ R
  hi : (R:ℝ) ≤ 2 * max 1 (ratio α F A J G D d.p.T)
  cap : d.C = 32*κ

theorem valid (hj : 0 ≤ J) (hv : 0 < V) (h : d.Range box R α F A G D κ)
    {r : Coord} (s : r ∈ d.cells) :
    (d.atom r).Valid box R := by
  have l := h.numbers.link
  exact (d.atom r).validOfDyadic hj hv
    (matchPack d.h d.k l _ _ _ _ _ _) (d.legal h.numbers s)
    (Data.sameDyadic (i:=r.z) (j:=r.i) h.scaleA)
    (Data.sameDyadic (i:=r.w) (j:=r.j) h.scaleB)
    (h.liveA.occupied l.left r.z r.i) (h.liveB.occupied l.right r.w r.j)
    h.lo h.hi h.cap d.a.w.int.aestronglyMeasurable d.b.w.int.aestronglyMeasurable
end Tile
open _root_.Gap287.G41.Detector.Data Tile

end Gap287.G41.Detector
end G41DetectSupport

noncomputable section G41DetectGroups

/-! Regroup paid rectangles by the trace parameters, before
taking absolute values. No sum of individual absolute values needs
to be bounded by the trace theorem. -/
namespace Gap287.G41.Detector
open Finset TraceSum
open scoped Classical
set_option maxHeartbeats 3600000

structure Grouped (ι : Type) (s : Column.Sizes) (U V W : ℝ) where
  limits : Shift.Guards s U V W
  raw : Lattice.Auxiliary s W 0
  all : Batch ι s.J U V
  index : ι → Index
  param : ι → ℕ
  out : ∀ i ∈ all.labels, index i ∈ raw.set
  inner : ∀ i ∈ all.labels, param i ∈ raw.qs (index i)

namespace Grouped
variable {ι : Type} {s : Column.Sizes} {U V W : ℝ} (p : Grouped ι s U V W)

def part (j : Index) (q : ℕ) : Batch ι s.J U V :=
  ⟨(p.all.labels.filter fun i => p.index i = j).filter fun i => p.param i = q,p.all.tile⟩

theorem mem {j : Index} {q : ℕ} {i : ι} (h : i ∈ (p.part j q).labels) :
    i ∈ p.all.labels ∧ p.index i = j ∧ p.param i = q := by
  obtain ⟨v,e⟩ := mem_filter.mp h
  exact ⟨(mem_filter.mp v).1,(mem_filter.mp v).2,e⟩

theorem parts (I : Finset ℕ) :
    p.all.price I =
      ∑ j ∈ p.raw.set, ∑ q ∈ p.raw.qs j, (p.part j q).price I := by
  rw [Batch.price,← sum_fiberwise_of_maps_to p.out]
  apply sum_congr rfl
  intro j _
  have h : ∀ i ∈ (p.all.labels.filter fun i => p.index i = j), p.param i ∈ p.raw.qs j := by
    intro i hi
    obtain ⟨u,e⟩ := mem_filter.mp hi
    rw [← e]
    exact p.inner i u
  exact (sum_fiberwise_of_maps_to h _).symm

def charge (i : ι) := p.raw.boxes (p.index i) (p.param i)

structure Good (I : Finset ℕ) : Prop where
  link : ∀ i ∈ p.all.labels, let t := p.all.tile i
    Link (p.charge i) t.p t.a t.b
  support : ∀ i ∈ p.all.labels, let t := p.all.tile i
    t.a.Supported I ∧ t.b.Supported I
  paid : ∀ j ∈ p.raw.set, ∀ q ∈ p.raw.qs j,
    (p.part j q).family.Valid (p.raw.boxes j q) s.A s.R s.G s.V

variable {p} {I : Finset ℕ} (a : p.Good I)

def Good.block : Shift.Block (Σ _ : ι, Coord) s U V W :=
  ⟨p.limits,p.raw,fun j q => (p.part j q).family,a.paid⟩

theorem Good.price : p.all.price I = a.block.value := by
  rw [p.parts,Shift.Block.value]
  refine sum_congr rfl fun j _ => sum_congr rfl fun q _ => ?_
  apply (p.part j q).amount
  · intro i hi
    obtain ⟨v,e,g⟩ := p.mem hi
    have h := a.link i v
    rw [charge,e,g] at h
    exact h
  · exact fun i hi => (a.support i (p.mem hi).1).1
  exact fun i hi => (a.support i (p.mem hi).1).2

include a in
theorem Good.bound {C x : ℝ} {k : ℕ} (cp : 1 ≤ C)
    (gain : (s.F:ℝ)*s.B*s.Q^2*s.D^4 ≤ C*s.J^2)
    (g : Lattice.Scale s k x) :
    ‖p.all.price I‖ ≤ 2 * (Lift.price (Lift.dataShape s C cp gain) * U^4 * W^(67/32:ℝ)) := by
  rw [a.price]
  exact a.block.bound cp gain g
end Grouped
open Grouped

end Gap287.G41.Detector
end G41DetectGroups
