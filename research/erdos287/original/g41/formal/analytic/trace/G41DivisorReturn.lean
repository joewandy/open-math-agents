import G41Lattice
import G41DivisorUnits
import G41DivisorColumn
import G41DivisorGeometry

noncomputable section G41LatticeProduct

/-! Raw Poisson sums for a pair of complete auxiliary products.
The Fourier variables and the coprime residues are unchanged. -/
namespace Gap287.G41.Lattice
open Finset Trace TraceSum Column
open scoped Classical
set_option maxHeartbeats 3200000

variable {s : Sizes} {L x₀ : ℝ} {j k : ℕ}

structure Auxiliary (s : Sizes) (L : ℝ) (j : ℕ) where
  set : Finset Index
  qs : Index → Finset ℕ
  boxes : Index → ℕ → Box
  upper : ∀ i ∈ set, paired s.B s.Q s.D s.F i
  inner : ∀ i ∈ set, ∀ q ∈ qs i, q ∈ interval s.Q
  fixed : ∀ i ∈ set, ∀ q ∈ qs i, let p := boxes i q
    p.A = 2*s.A ∧ p.b = s.Δ*i.b ∧ p.m = s.Δ*q*i.d₁*i.d₂ ∧
    p.n = s.Δ*i.q'*i.d₃*i.d₄ ∧ p.r.natAbs = s.Δ*q*(s.α*i.t) ∧
    p.s.natAbs = s.Δ*i.q'*(s.α*i.t') ∧
    p.H = p.b*max p.m p.n*height s L j*s.R ∧
    p.K = height s L j*(p.b*min p.m p.n)

theorem jointControls (g : Scale s k x₀) (hl : 1 ≤ L) (a : Auxiliary s L j)
    {i : Index} (hi : i ∈ a.set) {q : ℕ} (hq : q ∈ a.qs i) :
    Budget (a.boxes i q) (τ₀ x₀ (radius L j)) := by
  obtain ⟨_,hb,hm,hn,hr,hs,hh,_⟩ := a.fixed i hi q hq
  have ai := a.upper i hi
  have aq := a.inner i hi q hq
  simp only [TraceSum.paired,interval,mem_Icc] at ai aq
  obtain ⟨⟨_,b⟩,⟨_,q'⟩,⟨_,u⟩,⟨_,v⟩,⟨_,y⟩,⟨_,z⟩,⟨_,t⟩,⟨_,t'⟩⟩ := ai
  have r := aq.2
  refine envelope g hl ?_ ?_ hh.le ?_
  · rw [hb,mul_comm 2 s.Δ,mul_assoc];gcongr
  · rw [hm,hn,show 8*s.Δ*s.Q*s.D^2 = s.Δ*(2*s.Q)*(4*s.D^2)*1 by ring]
    apply max_le <;> gcongr
  · rw [hr,hs,show 4*s.Δ*s.Q*s.α*s.F = s.Δ*(2*s.Q)*(s.α*(2*s.F)) by ring]
    apply max_le <;> gcongr

structure Layer (s : Sizes) (L : ℝ) (j : ℕ) extends Auxiliary s L j where
  points : Index → ℕ → Finset Raw
  value : Index → ℕ → Raw → ℂ
  support : ∀ i ∈ set, ∀ q ∈ qs i, ∀ r ∈ points i q,
    Legal (boxes i q) r ∧ Within (boxes i q) (code (boxes i q) r) ∧
      s.A^2*(r.x.gcd r.y) ≤ r.x*r.y*s.G
  decay : ∀ i ∈ set, ∀ q ∈ qs i, ∀ r ∈ points i q,
    ‖value i q r‖ ≤ s.V / (2^j:ℝ)^8 * ((s.J:ℝ)^4 / (s.R:ℝ)^2)

section
variable (d : Layer s L j)

def Layer.block : Blocks where
  qset := d.qs
  box := d.boxes
  reps := fun i q => (d.points i q).image (code (d.boxes i q))

def Layer.weight (i : Index) (q : ℕ) (e : Entry) :=
  ∑ r ∈ d.points i q, if code (d.boxes i q) r = e then d.value i q r else 0

theorem Layer.inj {i : Index} (hi : i ∈ d.set) {q : ℕ} (hq : q ∈ d.qs i) :
    Set.InjOn (code (d.boxes i q)) (d.points i q) := by
  apply (injective _).mono
  intro r hr
  have a := (d.support i hi q hq r hr).1
  exact ⟨a.x.1,a.y.1⟩

theorem Layer.same {i : Index} (hi : i ∈ d.set) {q : ℕ} (hq : q ∈ d.qs i)
    {r : Raw} (hr : r ∈ d.points i q) :
    d.weight i q (code (d.boxes i q) r) = d.value i q r := by
  unfold Layer.weight
  rw [sum_eq_single_of_mem r hr,ite_eq_left rfl]
  intro t ht h
  exact ite_eq_right (fun e => h (d.inj hi hq ht hr e))

theorem Layer.good (g : Scale s k x₀) (hl : 1 ≤ L) :
    Joint d.set d.block s.B s.Q s.D s.F s.A s.G (height s L j)
      (ceiling s.B s.Q s.D s.Δ (height s L j) s.R) (τ₀ x₀ (radius L j)) s.Δ s.α := by
  refine ⟨d.upper,d.inner,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    exact baseDiv g (grow s hl j).1 (mem_Icc.mp (d.upper i hi).1).2
  · exact fun i hi q hq => (d.fixed i hi q hq).2.1
  · exact fun i hi q hq => (d.fixed i hi q hq).2.2.1
  · exact fun i hi q hq => (d.fixed i hi q hq).2.2.2.1
  · exact fun i hi q hq => (d.fixed i hi q hq).2.2.2.2.1
  · exact fun _ hi _ hq => jointControls g hl d.toAuxiliary hi hq
  · exact fun i hi q hq => (d.fixed i hi q hq).1.le
  · intro i hi q hq
    obtain ⟨_,b,m,n,_,_,h,t⟩ := d.fixed i hi q hq
    change (d.boxes i q).K ≤ _ ∧ (d.boxes i q).K ≤ _ ∧ _
    rw [t]
    exact ⟨Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (min_le_left ..)),
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (min_le_right ..)),
      jointCaps (d.upper i hi) (d.inner i hi q hq) b m n h.le⟩
  · intro i hi q hq e he
    obtain ⟨r,hr,rfl⟩ := mem_image.mp he
    have a := d.support i hi q hq r hr
    exact represent a.1 a.2.1
  · intro i hi q hq e he
    obtain ⟨r,hr,rfl⟩ := mem_image.mp he
    exact (d.support i hi q hq r hr).2.2

def Layer.sum : ℂ := ∑ i ∈ d.set, ∑ q ∈ d.qs i, ∑ r ∈ d.points i q,
    d.value i q r / (den (d.boxes i q) (code (d.boxes i q) r):ℂ)

theorem Layer.equality : d.sum = trace d.block d.set d.weight := by
  unfold Layer.sum trace
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro q hq
  rw [show d.block.reps i q = (d.points i q).image (code (d.boxes i q)) from rfl,
    sum_image (d.inj hi hq)]
  apply sum_congr rfl
  intro r hr
  rw [d.same hi hq hr]
  rfl

end

end Gap287.G41.Lattice
end G41LatticeProduct

noncomputable section G41LiftLattice

/-! Interface to the original raw signed Poisson lattice. Its old
Sizes type stores an F²-gain proof, so the unused legacy C slot is
filled with F*C. Every payment here uses the new Shape.C itself. -/
namespace Gap287.G41.Lift
open Finset Trace TraceSum
set_option maxHeartbeats 3200000

/-- Reuse the existing lattice under its two original length conditions.
The old gain field follows by multiplying the new gain by F. -/
def Shape.column (s : Shape) (first : s.F^2 ≤ s.A) (mixed : s.F*s.J ≤ s.A) :
    Column.Sizes where
  B := s.B
  Q := s.Q
  D := s.D
  F := s.F
  A := s.A
  G := s.G
  J := s.J
  R := s.R
  Δ := s.Δ
  α := s.α
  C := s.F * s.C
  V := s.V
  Z := s.Z
  T := s.T
  bp := s.bp
  qp := s.qp
  dp := s.dp
  fp := s.fp
  ap := s.ap
  jp := s.jp
  δp := s.δp
  rp := s.rp
  vp := s.vp
  cp := one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1 ≤ s.F from s.fp)) s.cp
  zp := s.zp
  tp := s.tp
  first := first
  mixed := mixed
  gain := by
    have h := mul_le_mul_of_nonneg_left s.gain (Nat.cast_nonneg (α := ℝ) s.F)
    convert h using 1 <;> ring

/-- A supplied legacy band can also be priced directly using any C
which satisfies the new inequality. Its stored legacy C is irrelevant. -/
def dataShape (s : Column.Sizes) (C : ℝ) (cp : 1 ≤ C)
    (gain : (s.F:ℝ)*s.B*s.Q^2*s.D^4 ≤ C*s.J^2) : Shape where
  B := s.B
  Q := s.Q
  D := s.D
  F := s.F
  A := s.A
  G := s.G
  J := s.J
  R := s.R
  Δ := s.Δ
  α := s.α
  C := C
  V := s.V
  Z := s.Z
  T := s.T
  bp := s.bp
  qp := s.qp
  dp := s.dp
  fp := s.fp
  ap := s.ap
  jp := s.jp
  δp := s.δp
  rp := s.rp
  vp := s.vp
  cp := cp
  zp := s.zp
  tp := s.tp
  first := (show s.F ≤ s.F^2 by rw [sq]; exact Nat.le_mul_of_pos_left _ s.fp).trans s.first
  mixed := by
    have h := Nat.pow_le_pow_left s.mixed 2
    rw [mul_pow] at h
    exact le_trans (Nat.mul_le_mul_right (s.J^2)
      (show s.F ≤ s.F^2 by rw [sq]; exact Nat.le_mul_of_pos_left _ s.fp)) h
  gain := gain

variable {s : Column.Sizes} {C x L : ℝ} {j k : ℕ}

theorem bandSecond (b : Lattice.Layer s L j) :
    Second b.set b.block s.Δ s.α := by
  intro i hi q hq
  exact (b.fixed i hi q hq).2.2.2.2.2.1

/-- The right frequency divisor cost does not depend on the annulus.
The scale and two numerator formulas already suffice to pay it. -/
theorem bandCap (g : Lattice.Scale s k x)
    (b : Lattice.Layer s L j) :
    DivCap b.set b.block (Divisors.cap x 1) := by
  rintro i hi ⟨q,hq⟩
  let p := b.boxes i q
  have eq : p.s.natAbs = s.Δ*s.α*(i.q'*i.t') := by
    rw [show p.s.natAbs = _ from bandSecond b i hi q hq]
    ring
  have sp : 0 < p.s.natAbs := Int.natAbs_pos.mpr p.sn
  have nm : i.q'*i.t' ≤ p.s.natAbs := Nat.le_of_dvd sp (eq.symm ▸ dvd_mul_left _ _)
  obtain ⟨_,qi,_,_,_,_,_,ti⟩ := b.upper i hi
  have ql : i.q' ≤ 2*s.Q := (mem_Icc.mp qi).2
  have tl : i.t' ≤ 2*s.F := (mem_Icc.mp ti).2
  have num : p.s.natAbs ≤ 4*s.Δ*s.Q*s.α*s.F := by
    rw [eq,show 4*s.Δ*s.Q*s.α*s.F = s.Δ*s.α*((2*s.Q)*(2*s.F)) by ring]
    gcongr
  have np : p.s.natAbs ≤ p.s.natAbs^2 := by
    rw [sq]
    exact Nat.le_mul_of_pos_left _ sp
  have hi' : ((i.q'*i.t':ℕ):ℝ) ≤ (4*(s.Δ:ℝ)*s.Q*s.α*s.F)^2 := by
    exact_mod_cast nm.trans (np.trans (Nat.pow_le_pow_left num 2))
  have upper : (4*(s.Δ:ℝ)*s.Q*s.α*s.F)^2 ≤ x^(10*k) :=
    (le_add_of_nonneg_left (sq_nonneg _)).trans g.product
  apply Divisors.index g.param g.loc le_rfl
  simpa using hi'.trans upper

/-- The original raw support supplies all hypotheses of the joint
bound, including the two sign-sensitive rows, the factor payment and
the radius-independent divisor cap. -/
def fromBand (cp : 1 ≤ C) (gain : (s.F:ℝ)*s.B*s.Q^2*s.D^4 ≤ C*s.J^2)
    (g : Lattice.Scale s k x) (hl : 1 ≤ L)
    (b : Lattice.Layer s L j) : Shell (dataShape s C cp gain) L j :=
  { X := Lattice.height s L j
    τ := Lattice.τ₀ x (Column.radius L j)
    θ := Divisors.cap x 1
    set := b.set
    boxes := b.block
    w := b.weight
    xp := (Lattice.grow s hl j).2.2.1
    tp := (Lattice.τcap g (Lattice.grow s hl j).1).1
    div := (Lattice.τcap g (Lattice.grow s hl j).1).2
    low := (Lattice.grow s hl j).2.1
    width := (Lattice.grow s hl j).2.2.2
    good := b.good g hl
    second := bandSecond b
    cap := bandCap g b
    fixedDiv := by
      have h : (Divisors.cap x 1 : ℝ) ≤ s.T * (1:ℝ)^(1/32:ℝ) := (Lattice.τcap g le_rfl).2
      change (Divisors.cap x 1 : ℝ) ≤ s.T
      simpa using h
    wt := by
      intro i hi q hq e he
      obtain ⟨r,hr,rfl⟩ := mem_image.mp he
      rw [b.same hi hq hr]
      exact b.decay i hi q hq r hr }

theorem bandOne (cp : 1 ≤ C) (gain : (s.F:ℝ)*s.B*s.Q^2*s.D^4 ≤ C*s.J^2)
    (g : Lattice.Scale s k x) (hl : 1 ≤ L)
    (b : Lattice.Layer s L j) :
    ‖b.sum‖ ≤ price (dataShape s C cp gain) * (((L*2^j) ^ (1/32 : ℝ))^4 * (L * 2^j)^4 / (2^j : ℝ)^8) := by
  rw [b.equality]
  exact one (fromBand cp gain g hl b) hl

/-- A bound directly on the raw annular series of G41Lattice. The
constant uses C only once, including when the legacy data structure
contains F*C in its old gain field. -/
theorem summed (cp : 1 ≤ C) (gain : (s.F:ℝ)*s.B*s.Q^2*s.D^4 ≤ C*s.J^2)
    (g : Lattice.Scale s k x) (hl : 1 ≤ L)
    (d : ∀ j, Lattice.Layer s L j) :
    Summable (fun j => (d j).sum) ∧
    ∑' j, ‖(d j).sum‖ ≤ 8/7 * price (dataShape s C cp gain) * L^(33/8 : ℝ) ∧
    ‖∑' j, (d j).sum‖ ≤ 8/7 * price (dataShape s C cp gain) * L^(33/8 : ℝ) := by
  apply Fourier.series hl (pricePos (dataShape s C cp gain))
  intro j
  exact bandOne cp gain g hl (d j)

/-- In particular a Shape satisfying the two original length
conditions can use the legacy lattice without the old gain threshold. -/
theorem summedOfShape {a : Shape} {first : a.F^2 ≤ a.A} {mixed : a.F*a.J ≤ a.A}
    (g : Lattice.Scale (a.column first mixed) k x) (hl : 1 ≤ L)
    (d : ∀ j, Lattice.Layer (a.column first mixed) L j) :
    Summable (fun j => (d j).sum) ∧
    ∑' j, ‖(d j).sum‖ ≤ 8/7 * price a * L^(33/8 : ℝ) ∧
    ‖∑' j, (d j).sum‖ ≤ 8/7 * price a * L^(33/8 : ℝ) :=
  summed (s := a.column first mixed) a.cp a.gain g hl d

end Gap287.G41.Lift
end G41LiftLattice

noncomputable section G41ShiftLattice

/-! Recover the post-integration weights from genuine Lattice.Layer data.
The legacy annular decay is obtained by a scalar normalization, which is
undone exactly. A tighter bound on the differences keeps the first
Mellin guard independent of the determinant Fourier guard. -/
namespace Gap287.G41.Shift
open Finset Trace TraceSum
set_option maxHeartbeats 3300000

def trim (p : Box) (X : ℕ) : Box :=
  {p with K := X * (p.b * min p.m p.n)}

def tighten (d : Blocks) (X : ℕ) : Blocks :=
  {d with box := fun i q => trim (d.box i q) X}

def factor (U : ℝ) (j : ℕ) : ℂ := (U:ℂ)^2 * (2^j:ℂ)^2

theorem norm_factor (U : ℝ) (j : ℕ) :
    ‖factor U j‖ = U^2 * (2^j:ℝ)^2 := by
  unfold factor
  rw [norm_mul,norm_pow,norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,Complex.norm_two]

theorem normalize {v V U : ℝ} {j : ℕ} {z : ℂ} (hu : 0 < U)
    (h : ‖z‖ ≤ V * U^2 / (2^j:ℝ)^6 * v) :
    ‖z / factor U j‖ ≤ V / (2^j:ℝ)^8 * v := by
  rw [norm_div,norm_factor,div_le_iff₀ (by positivity)]
  exact h.trans_eq (by field_simp)

theorem recover {v V U : ℝ} {j : ℕ} {z : ℂ}
    (h : ‖z‖ ≤ V / (2^j:ℝ)^8 * v) :
    ‖factor U j * z‖ ≤ V * U^2 / (2^j:ℝ)^6 * v := by
  rw [norm_mul,norm_factor]
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ U^2 * (2^j:ℝ)^2)).trans_eq
    (by field_simp)

variable {s : Column.Sizes} {k j : ℕ} {x U W C : ℝ}

def Tight (b : Lattice.Layer s W j) (U : ℝ) : Prop :=
  ∀ i ∈ b.set, ∀ q ∈ b.qs i, ∀ r ∈ b.points i q,
    Lattice.Within (trim (b.boxes i q) (Lattice.height s U j)) (Lattice.code (b.boxes i q) r)

theorem trimmedGood (g : Lattice.Scale s k x) (hw : 1 ≤ W)
    (b : Lattice.Layer s W j) (t : Tight b U) :
    Joint b.set (tighten b.block (Lattice.height s U j)) s.B s.Q s.D s.F s.A s.G
      (Lattice.height s U j) (ceiling s.B s.Q s.D s.Δ (Lattice.height s W j) s.R)
      (Lattice.τ₀ x (Column.radius W j)) s.Δ s.α := by
  have d := b.good g hw
  refine ⟨d.outer,d.qs,d.tau,d.b,d.m,d.n,d.r,d.bound,d.cap,?_,?_,d.factors⟩
  · intro i hi q hq
    exact ⟨Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (min_le_left ..)),
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (min_le_right ..)),
      (d.widths i hi q hq).2.2⟩
  · intro i hi q hq e he
    obtain ⟨r,hr,rfl⟩ := mem_image.mp he
    have l := (b.support i hi q hq r hr).1
    exact Lattice.represent (p := trim (b.boxes i q) (Lattice.height s U j))
      ⟨l.x,l.y,l.z,l.w,l.inv,l.i,l.j,l.left,l.right,l.small⟩ (t i hi q hq r hr)

def fromBand (cp : 1 ≤ C) (gain : (s.F:ℝ)*s.B*s.Q^2*s.D^4 ≤ C*s.J^2)
    (g : Lattice.Scale s k x) (hu : 1 ≤ U) (hw : 1 ≤ W)
    (b : Lattice.Layer s W j) (t : Tight b U) : Shell (Lift.dataShape s C cp gain) U W j :=
  let d := Lift.fromBand cp gain g hw b
  { X := Lattice.height s U j
    Y := d.X
    τ := d.τ
    θ := d.θ
    set := b.set
    boxes := tighten b.block (Lattice.height s U j)
    w := fun i q e => factor U j * b.weight i q e
    xp := (Lattice.grow s hu j).2.2.1
    yp := d.xp
    tp := d.tp
    div := d.div
    width := (Lattice.grow s hu j).2.2.2
    height := d.width
    good := trimmedGood g hw b t
    second := d.second
    cap := d.cap
    fixedDiv := d.fixedDiv
    wt := fun i hi q hq e he => recover (d.wt i hi q hq e he) }

theorem unscale (cp : 1 ≤ C) (gain : (s.F:ℝ)*s.B*s.Q^2*s.D^4 ≤ C*s.J^2)
    (g : Lattice.Scale s k x) (hu : 1 ≤ U) (hw : 1 ≤ W)
    (b : Lattice.Layer s W j) (t : Tight b U) :
    let d := fromBand cp gain g hu hw b t
    trace d.boxes d.set d.w = factor U j * b.sum := by
  rw [b.equality]
  simp only [fromBand,trace,tighten,trim,den,mul_sum,mul_div_assoc]

theorem summed (cp : 1 ≤ C) (gain : (s.F:ℝ)*s.B*s.Q^2*s.D^4 ≤ C*s.J^2)
    (g : Lattice.Scale s k x) (hu : 1 ≤ U) (hw : 1 ≤ W)
    (d : ∀ j, Lattice.Layer s W j) (t : ∀ j, Tight (d j) U) :
    let P := Lift.price (Lift.dataShape s C cp gain) * U^4 * W^(67/32:ℝ)
    Summable (fun j => factor U j * (d j).sum) ∧
    ∑' j, ‖factor U j * (d j).sum‖ ≤ 2 * P ∧
    ‖∑' j, factor U j * (d j).sum‖ ≤ 2 * P := by
  apply series
  intro j
  rw [← unscale cp gain g hu hw (d j) (t j)]
  exact one (fromBand cp gain g hu hw (d j) (t j)) hu hw

end Gap287.G41.Shift
end G41ShiftLattice

noncomputable section G41ShiftSupport

/-! Match both anisotropic guards with the integer heights in the
existing lattice. The factor 64 pays for rounding and the ratio of the
two full detector moduli. -/
namespace Gap287.G41.Shift
open Finset Trace TraceSum
set_option maxHeartbeats 3500000

variable {s : Column.Sizes} {U W V : ℝ} {j : ℕ} {p : Frame} {u v : Row}

theorem height_min (s : Column.Sizes) (hz : 64 ≤ s.Z) (hw : 1 ≤ W) (j : ℕ) :
    32 * (W * 2^j) * s.A ≤ (Lattice.height s W j:ℝ) * s.J := by
  let t := s.Z * (W * 2^j) * s.A / s.J
  have one : (1:ℝ) ≤ Lattice.height s W j := by
    exact_mod_cast (Lattice.grow s hw j).2.2.1
  have floor : t < (Lattice.height s W j:ℝ)+1 := Nat.lt_floor_add_one t
  have jp : (0:ℝ) < s.J := by exact_mod_cast s.jp
  have low : 64 * (W*2^j) * s.A ≤ s.Z * (W*2^j) * s.A := by gcongr
  have up : t ≤ 2 * (Lattice.height s W j:ℝ) := by linarith
  have h := (div_le_iff₀ jp).mp up
  linarith

/-- Each grouped row modulus lies in [ΔQD², 8ΔQD²]. -/
theorem rotationCaps (b : Lattice.Auxiliary s W j)
    {i : Index} (hi : i ∈ b.set) {q : ℕ} (hq : q ∈ b.qs i) :
    let t := b.boxes i q
    max t.m t.n ≤ 8 * min t.m t.n := by
  obtain ⟨_,_,hm,hn,_⟩ := b.fixed i hi q hq
  have a := b.upper i hi
  have q0 := b.inner i hi q hq
  simp only [TraceSum.paired,interval,mem_Icc] at a q0
  obtain ⟨_,⟨ql,qh⟩,⟨xl,xh⟩,⟨yl,yh⟩,⟨zl,zh⟩,⟨wl,wh⟩,_⟩ := a
  obtain ⟨l,h⟩ := q0
  let t := b.boxes i q
  have low : s.Δ*s.Q*s.D^2*1 ≤ min t.m t.n := by
    unfold t
    rw [hm,hn]
    apply le_min <;> gcongr
  apply le_trans _ (Nat.mul_le_mul_left 8 low)
  change max (b.boxes i q).m (b.boxes i q).n ≤ _
  rw [hm,hn,show 8 * (s.Δ*s.Q*s.D^2*1) = s.Δ*(2*s.Q)*(4*s.D^2)*1 by ring]
  apply max_le <;> gcongr

theorem calibrated {box : Box}
    (hz : 64 ≤ s.Z) (hu : 1 ≤ U) (uw : U ≤ W) (vv : 0 ≤ V) (vw : V ≤ W)
    (m : u.m ≤ max box.m box.n) (mm : max box.m box.n ≤ 8 * min box.m box.n)
    (hb : box.b = p.b)
    (hh : box.H = box.b * max box.m box.n * Lattice.height s W j * s.R)
    (xy : max (p.x:ℝ) p.y ≤ 2*s.A)
    (sp : stretch p u s.J ≤ 4*s.R) :
    Sized p u s.J (U*2^j) (V*2^j) box.H (trim box (Lattice.height s U j)).K := by
  have up : 0 ≤ U := zero_le_one.trans hu
  have wp : 0 ≤ W := up.trans uw
  have rp : (1:ℝ) ≤ s.R := by exact_mod_cast s.rp
  have m1 : (u.m:ℝ) ≤ ((max box.m box.n:ℕ):ℝ) := by exact_mod_cast m
  have m2 : (u.m:ℝ) ≤ 8 * ((min box.m box.n:ℕ):ℝ) := by exact_mod_cast m.trans mm
  have scale : U*2^j + stretch p u s.J * (V*2^j) ≤ 5 * (W*2^j) * s.R := by
    calc
      _ ≤ W*2^j * s.R + 4*s.R * (W*2^j) := by
        apply add_le_add
        · exact le_trans (by gcongr) (le_mul_of_one_le_right (by positivity) rp)
        · exact mul_le_mul sp (by gcongr) (by positivity) (by positivity)
      _ = _ := by ring
  have xys : (p.x:ℝ)+p.y ≤ 4*s.A := by linarith [(max_le_iff.mp xy).1,(max_le_iff.mp xy).2]
  constructor
  · rw [hh,hb]
    simp only [Nat.cast_mul]
    calc
      _ ≤ 2*s.A * p.b * ((max box.m box.n:ℕ):ℝ) * (5 * (W*2^j) * s.R) := by
        exact mul_le_mul (by gcongr) scale
          (add_nonneg (by positivity)
            (mul_nonneg (stretch_nonneg _ _ (by positivity)) (by positivity))) (by positivity)
      _ = p.b * ((max box.m box.n:ℕ):ℝ) * s.R * (10 * (W*2^j) * s.A) := by ring
      _ ≤ p.b * ((max box.m box.n:ℕ):ℝ) * s.R * ((Lattice.height s W j:ℝ)*s.J) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply le_trans _ (height_min s hz (hu.trans uw) j)
        gcongr
        norm_num
      _ = _ := by ring
  · simp only [trim,hb,Nat.cast_mul]
    calc
      _ ≤ 4*s.A * (p.b:ℝ) * (8 * ((min box.m box.n:ℕ):ℝ)) * (U*2^j) := by gcongr
      _ = p.b * ((min box.m box.n:ℕ):ℝ) * (32 * (U*2^j) * s.A) := by ring
      _ ≤ p.b * ((min box.m box.n:ℕ):ℝ) * ((Lattice.height s U j:ℝ)*s.J) :=
        mul_le_mul_of_nonneg_left (height_min s hz hu j) (by positivity)
      _ = _ := by ring

end Gap287.G41.Shift
end G41ShiftSupport

noncomputable section G41ShiftAtom

/-! Finite families of signed shifted products. Each outer label keeps
its own two kernel pairs. Multiple labels can contribute to one raw
unit and rotation, with the total preimage norm explicitly charged. -/
namespace Gap287.G41.Shift
open Finset MeasureTheory Trace TraceSum
open scoped Classical
set_option maxHeartbeats 3200000

structure Atom (J U V : ℝ) where
  p : Frame
  u : Row
  v : Row
  g : Kernel J U V
  h : Kernel J U V
  weight : ℂ
  C : ℝ

abbrev Position := Key × Key

def position (r : Lattice.Raw) : Position := ((r.l₁,r.l₂),(r.l₃,r.l₄))

variable {J U V : ℝ}

namespace Atom

variable (a : Atom J U V)

def code (t : Position) := raw a.p a.u a.v t.1 t.2

def terms (j : ℕ) : Finset Position :=
  keys a.p a.u V j ×ˢ keys a.p a.v V j

def coefficient (j : ℕ) (t : Position) :=
  a.weight * piece a.g a.h a.p a.u a.v j t.1 t.2

def active (j : ℕ) : Finset Lattice.Raw :=
  ((a.terms j).filter fun t => a.coefficient j t ≠ 0).image a.code

def pays (r : Lattice.Raw) := a.code (position r) = r

def budget : ℝ := ‖a.weight‖ * (1024 * a.g.pay * a.h.pay * a.C^2)

def divisor (box : Box) (r : Lattice.Raw) :=
  (den box (Lattice.code box r):ℂ)

def value (box : Box) : ℂ :=
  a.weight / divisor box (a.code ((0,0),(0,0))) *
  ((∫ η, a.g.term a.p a.u η) * ∫ ξ, a.h.term a.p a.v ξ)

def rawTerm (j : ℕ) (r : Lattice.Raw) :=
  if r ∈ a.active j then a.coefficient j (position r) else 0

theorem injective : Function.Injective a.code := by
  intro t t' h
  exact congrArg position h

theorem owns {r : Lattice.Raw} {j : ℕ} (hit : r ∈ a.active j) : a.pays r := by
  obtain ⟨t,_,rfl⟩ := mem_image.mp hit
  rfl

theorem collapse (box : Box) (j : ℕ) :
    ∑ r ∈ a.active j, a.coefficient j (position r) / divisor box r =
    a.weight / divisor box (a.code ((0,0),(0,0))) *
      ∑ k ∈ keys a.p a.u V j, ∑ l ∈ keys a.p a.v V j,
        piece a.g a.h a.p a.u a.v j k l := by
  rw [active,sum_image a.injective.injOn]
  calc
    _ = ∑ t ∈ a.terms j, a.coefficient j t / divisor box (a.code t) := by
      apply sum_subset (filter_subset ..)
      intro t ht hn
      have z : a.coefficient j t = 0 := by
        by_contra h
        exact hn (mem_filter.mpr ⟨ht,h⟩)
      rw [show position (a.code t) = t from rfl,z,zero_div]
    _ = _ := by
      rw [terms,sum_product,mul_sum]
      apply sum_congr rfl
      intro k _
      rw [mul_sum]
      apply sum_congr rfl
      intro l _
      rw [coefficient,show divisor box (a.code (k,l)) = divisor box (a.code ((0,0),(0,0))) from rfl]
      dsimp only
      ring

theorem series (box : Box) (hv : 0 < V) (hg : Integrable a.g.a) (hh : Integrable a.h.a) :
    HasSum (fun j => ∑ r ∈ a.active j, a.coefficient j (position r) / divisor box r)
      (a.value box) := by
  simp_rw [a.collapse box]
  exact (partition a.p a.u a.v hv hg hh).mul_left _

structure Valid (box : Box) (R : ℕ) : Prop where
  agree : Matches box a.p a.u a.v
  pos : 0 ≤ a.C
  lower : (R:ℝ) ≤ a.C * stretch a.p a.u J ∧ (R:ℝ) ≤ a.C * stretch a.p a.v J
  upper : stretch a.p a.u J ≤ 4*R ∧ stretch a.p a.v J ≤ 4*R
  integrable : Integrable a.g.a ∧ Integrable a.h.a
  legal : Lattice.Legal box (a.code ((0,0),(0,0)))

theorem budget_nonneg (hj : 0 < J) (hu : 0 < U) : 0 ≤ a.budget := by
  have g := a.g.pay_nonneg a.p a.u hj hu
  have h := a.h.pay_nonneg a.p a.v hj hu
  unfold budget
  positivity

theorem rawBound {box : Box} {R : ℕ} (good : a.Valid box R)
    (hj : 0 < J) (hu : 0 < U) (hv : 0 < V) (hr : 0 < R)
    (j : ℕ) (r : Lattice.Raw) :
    ‖a.rawTerm j r‖ ≤ (if a.pays r then a.budget else 0) *
      (U^2 / (2^j:ℝ)^6 * (J^4 / R^2)) := by
  unfold rawTerm
  split
  · rename_i h
    rw [ite_eq_left (a.owns h),coefficient,norm_mul]
    have p : (0:ℝ) < R := by exact_mod_cast hr
    apply le_trans (mul_le_mul_of_nonneg_left (pieceBound hj hu hv p good.pos
      good.lower.1 good.lower.2) (norm_nonneg _))
    exact le_of_eq (by unfold budget;ring)
  · have p := a.budget_nonneg hj hu
    rw [norm_zero]
    split <;> positivity

end Atom
end Gap287.G41.Shift
end G41ShiftAtom
