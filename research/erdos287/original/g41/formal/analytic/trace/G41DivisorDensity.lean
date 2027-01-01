import G41DivisorReturn
import G41DivisorGeometry

noncomputable section G41ShiftFamily

/-! Amalgamate collisions with a local bound on total preimage
weight. Labels can repeat all six unit and detector coordinates. -/
namespace Gap287.G41.Shift
open Finset Trace TraceSum
open scoped Classical
set_option maxHeartbeats 3500000

structure Family (ι : Type) (J U V : ℝ) where
  labels : Finset ι
  atom : ι → Atom J U V

namespace Family

variable {ι : Type} {U V J : ℝ} (f : Family ι J U V)

def points (j : ℕ) := f.labels.biUnion (fun i => (f.atom i).active j)
def weight (j : ℕ) (r : Lattice.Raw) := ∑ i ∈ f.labels, (f.atom i).rawTerm j r
def amount (box : Box) := ∑ i ∈ f.labels, (f.atom i).value box

def preimage (r : Lattice.Raw) :=
  ∑ i ∈ f.labels, if (f.atom i).pays r then (f.atom i).budget else 0

structure Valid (box : Box) (A R G : ℕ) (B : ℝ) : Prop where
  localData : ∀ i ∈ f.labels, (f.atom i).Valid box R
  factors : ∀ i ∈ f.labels, let p := (f.atom i).p
    A^2 * p.x.gcd p.y ≤ p.x * p.y * G
  cap : ∀ r, f.preimage r ≤ B

variable {box : Box} {A R G : ℕ} {B : ℝ}

theorem weightBound (valid : f.Valid box A R G B) (hj : 0 < J)
    (hu : 0 < U) (hv : 0 < V) (hr : 0 < R) (j : ℕ) (r : Lattice.Raw) :
    ‖f.weight j r‖ ≤ B * U^2 / (2^j:ℝ)^6 * (J^4 / R^2) := by
  let D := U^2 / (2^j:ℝ)^6 * (J^4 / R^2)
  have positive : 0 ≤ D := by unfold D; positivity
  unfold weight
  apply le_trans (norm_sum_le ..)
  calc
    _ ≤ ∑ i ∈ f.labels, (if (f.atom i).pays r then (f.atom i).budget else 0) * D :=
      sum_le_sum fun i hi => (f.atom i).rawBound (valid.localData i hi) hj hu hv hr j r
    _ = f.preimage r * D := by rw [preimage,sum_mul]
    _ ≤ B * D := mul_le_mul_of_nonneg_right (valid.cap r) positive
    _ = _ := by unfold D; ring

theorem regroup (box : Box) (j : ℕ) :
    ∑ r ∈ f.points j, f.weight j r / Atom.divisor box r =
      ∑ i ∈ f.labels, ∑ r ∈ (f.atom i).active j,
        (f.atom i).coefficient j (position r) / Atom.divisor box r := by
  simp only [weight,sum_div]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  have sub : (f.atom i).active j ⊆ f.points j :=
    fun r hr => mem_biUnion.mpr ⟨i,hi,hr⟩
  rw [← sum_subset sub]
  · apply sum_congr rfl
    intro r hr
    rw [Atom.rawTerm,ite_eq_left hr]
  · intro r _ hn
    rw [Atom.rawTerm,ite_eq_right hn,zero_div]

theorem series (valid : f.Valid box A R G B) (hv : 0 < V) :
    HasSum (fun j => ∑ r ∈ f.points j, f.weight j r / Atom.divisor box r) (f.amount box) := by
  simp_rw [f.regroup box]
  exact hasSum_sum fun i hi => (f.atom i).series box hv
    (valid.localData i hi).integrable.1 (valid.localData i hi).integrable.2

end Family
end Gap287.G41.Shift
end G41ShiftFamily

noncomputable section G41ShiftDensity

/-! The required integrability of a determinant Fourier coefficient
already follows from its eighth-power envelope and measurability. -/
namespace Gap287.G41.Shift
open MeasureTheory
set_option maxHeartbeats 1800000

theorem Decay.quadratic {z : ℂ} {P d : ℝ} (h : Decay z P d) (hd : 0 ≤ d) :
    ‖z‖ * (1+d)^2 ≤ 4*P := by
  rcases le_total d 1 with m | m
  · have a : (1+d)^2 ≤ 4 := by
      exact (pow_le_pow_left₀ (by positivity) (show 1+d ≤ 2 by linarith) 2).trans_eq (by norm_num)
    exact (mul_le_mul h.size a (sq_nonneg _) ((norm_nonneg _).trans h.size)).trans_eq (mul_comm ..)
  · have a : (1+d)^2 ≤ 4*d^8 := calc
      _ ≤ (2*d)^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ = 4*d^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ m (by norm_num)) (by norm_num)
    have t := mul_le_mul_of_nonneg_left a (norm_nonneg z)
    linarith [h.tail]

theorem Kernel.coefficientIntegrable {J U V : ℝ} (g : Kernel J U V)
    (hv : 0 < V) (ha : AEStronglyMeasurable g.a volume) : Integrable g.a := by
  apply (Fourier.finite.const_mul (4*g.P*(1+V)^2)).mono' ha
  apply Filter.Eventually.of_forall
  intro η
  have gp := (norm_nonneg _).trans (g.fourier η).size
  have pp : (1:ℝ) ≤ 1+|η| := by simp
  have a : 1 + |η| ≤ (1+V) * (1+|η|/V) := by
    have e : V*(|η|/V) = |η| := mul_div_cancel₀ _ hv.ne'
    have r : 0 ≤ |η|/V := by positivity
    linarith
  have b : ‖g.a η‖ * (1+|η|)^2 ≤ 4*g.P*(1+V)^2 := calc
    _ ≤ ‖g.a η‖ * ((1+V) * (1+|η|/V))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) a _) (norm_nonneg _)
    _ = ‖g.a η‖ * (1+|η|/V)^2 * (1+V)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((g.fourier η).quadratic (by positivity)) (sq_nonneg _)
  apply le_trans ((le_div_iff₀ (by positivity : 0 < (1+|η|)^2)).mpr b)
  rw [div_eq_mul_inv,Fourier.decay,← Real.rpow_natCast (1+|η|) 2,
    ← Real.rpow_neg (zero_le_one.trans pp)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le pp (by norm_num)) (by positivity)

end Gap287.G41.Shift
end G41ShiftDensity

noncomputable section G41ShiftCalibrate

/-! Compare the shift derivative against the physical determinant
window, including the unit case of the transverse factor. -/
namespace Gap287.G41.Shift
set_option maxHeartbeats 3200000

variable {p : Frame} {u : Row} {J A D G F α κ R : ℝ}

/-- A nonempty signed output window forces a lower bound even when
the nominal ratio is below one. -/
theorem nonempty {h h' : ℝ}
    (a : |h| ≤ 2*J) (a' : |h'| ≤ 2*J)
    (hit : 1 ≤ |(p.y*h - p.x*h') * u.slope p|) :
    1 ≤ 4 * stretch p u J := by
  apply le_trans hit
  rw [abs_mul]
  have b := abs_sub_le ((p.y:ℝ)*h) 0 ((p.x:ℝ)*h')
  rw [sub_zero,zero_sub,abs_neg,abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (p.y:ℝ)),
    abs_of_nonneg (by positivity : 0 ≤ (p.x:ℝ))] at b
  let m := max (p.x:ℝ) p.y
  have l : (p.y:ℝ) * |h| ≤ m * (2*J) :=
    mul_le_mul (le_max_right ..) a (abs_nonneg _) (by unfold m; positivity)
  have r : (p.x:ℝ) * |h'| ≤ m * (2*J) :=
    mul_le_mul (le_max_left ..) a' (abs_nonneg _) (by unfold m; positivity)
  calc
    _ ≤ (m * (2*J) + m * (2*J)) * |u.slope p| :=
      mul_le_mul_of_nonneg_right (b.trans (add_le_add l r)) (abs_nonneg _)
    _ = _ := by unfold m stretch; ring

def ratio (α F A J G D T : ℝ) := α * F * A * J / (G * D^2 * T)

/-- Dyadic comparison for the actual opposite factors, multiplier,
intersection and both auxiliary factors. κ pays for any shortening of
the product windows. α denotes the absolute magnitude here. -/
structure Dyadic (p : Frame) (u : Row) (α F A G D κ : ℝ) : Prop where
  ap : 0 ≤ α
  fp : 0 < F
  xp : 0 < A
  gp : 0 < G
  dp : 0 < D
  kp : 1 ≤ κ
  low : A ≤ κ * max (p.x:ℝ) p.y
  high : max (p.x:ℝ) p.y ≤ 2*A
  coeff : α*F ≤ |(u.a:ℝ)| ∧ |(u.a:ℝ)| ≤ 2*(α*F)
  shared : G ≤ p.G ∧ p.G ≤ 4*G
  aux : D^2 ≤ (u.D:ℝ) ∧ (u.D:ℝ) ≤ 4*D^2

theorem stretch_eq (p : Frame) (u : Row) (J : ℝ) :
    stretch p u J = |(u.a:ℝ)| * max (p.x:ℝ) p.y * J / (p.G * u.D * p.T) := by
  have g := p.gp
  have t := p.tp
  have d := u.dp
  unfold stretch Row.slope
  rw [abs_div,abs_of_pos (by positivity : 0 < p.G * u.D * p.T)]
  ring

theorem Dyadic.compare (d : Dyadic p u α F A G D κ) (hj : 0 ≤ J) :
    stretch p u J ≤ 4 * ratio α F A J G D p.T ∧
    ratio α F A J G D p.T ≤ 16 * κ * stretch p u J := by
  have t := p.tp
  have g := p.gp
  have z := u.dp
  have dp := d.dp
  have gp := d.gp
  have kp : 0 ≤ κ := zero_le_one.trans d.kp
  have ap := d.ap
  have fp := d.fp
  have xp := d.xp
  rw [stretch_eq,ratio,← mul_div_assoc,← mul_div_assoc]
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ (2*(α*F) * (2*A) * J) * (p.G * u.D * p.T) := by
        have a := d.coeff.2
        have b := d.high
        have c := d.aux.1
        have e := d.shared.1
        gcongr
      _ = _ := by ring
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ (|(u.a:ℝ)| * (κ * max (p.x:ℝ) p.y) * J) * (4*G * (4*D^2) * p.T) := by
        have a := d.coeff.1
        have b := d.low
        have c := d.aux.2
        have e := d.shared.2
        gcongr
      _ = _ := by ring

theorem Dyadic.payment (d : Dyadic p u α F A G D κ) (hj : 0 ≤ J)
    (vac : 1 ≤ 4 * stretch p u J)
    (lo : max 1 (ratio α F A J G D p.T) ≤ R)
    (hi : R ≤ 2 * max 1 (ratio α F A J G D p.T)) :
    stretch p u J ≤ 4 * R ∧ R ≤ 32 * κ * stretch p u J := by
  obtain ⟨a,b⟩ := d.compare hj
  refine ⟨a.trans (mul_le_mul_of_nonneg_left ((le_max_right ..).trans lo) (by norm_num)),?_⟩
  have c : 1 ≤ 16 * κ * stretch p u J := by
    have e := mul_le_mul_of_nonneg_right d.kp (stretch_nonneg p u hj)
    linarith
  apply le_trans hi
  exact (mul_le_mul_of_nonneg_left (max_le c b) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

theorem ceiling_ratio (r : ℝ) :
    max 1 r ≤ (⌈max 1 r⌉₊ : ℝ) ∧ (⌈max 1 r⌉₊ : ℝ) ≤ 2 * max 1 r := by
  have h : 1 ≤ max 1 r := le_max_left ..
  exact ⟨Nat.le_ceil _,by linarith [Nat.ceil_lt_add_one (zero_le_one.trans h)]⟩

end Gap287.G41.Shift
end G41ShiftCalibrate

noncomputable section G41ShiftData

/-! Sufficient conditions for the local atom and preimage bounds. -/
namespace Gap287.G41.Shift
open Finset Trace MeasureTheory
open scoped Classical
set_option maxHeartbeats 2600000

variable {J U V A F G D α κ : ℝ} {box : Box} {R : ℕ}

/-- A concrete sufficient support condition using the same signed
determinant and the two physical h-windows. -/
def Occupied (p : Frame) (u : Row) (J : ℝ) : Prop :=
  ∃ h h' : ℤ, |(h:ℝ)| ≤ 2*J ∧ |(h':ℝ)| ≤ 2*J ∧
    1 ≤ |((p.y:ℝ)*h - p.x*h') * u.slope p|

theorem Occupied.pays {p : Frame} {u : Row} (o : Occupied p u J) :
    1 ≤ 4 * stretch p u J := by
  obtain ⟨h,h',a,b,c⟩ := o
  exact nonempty a b c

theorem Atom.validOfDyadic (a : Atom J U V) (hj : 0 ≤ J) (hv : 0 < V)
    (m : Matches box a.p a.u a.v)
    (l : Lattice.Legal box (a.code ((0,0),(0,0))))
    (du : Dyadic a.p a.u α F A G D κ) (dv : Dyadic a.p a.v α F A G D κ)
    (u : Occupied a.p a.u J) (v : Occupied a.p a.v J)
    (lo : max 1 (ratio α F A J G D a.p.T) ≤ R)
    (hi : (R:ℝ) ≤ 2 * max 1 (ratio α F A J G D a.p.T))
    (cap : a.C = 32*κ)
    (hg : AEStronglyMeasurable a.g.a volume) (hh : AEStronglyMeasurable a.h.a volume) :
    a.Valid box R := by
  obtain ⟨a₁,a₂⟩ := du.payment hj u.pays lo hi
  obtain ⟨b₁,b₂⟩ := dv.payment hj v.pays lo hi
  have kp : 0 ≤ κ := zero_le_one.trans du.kp
  rw [← cap] at a₂ b₂
  exact ⟨m,by rw [cap]; positivity,⟨a₂,b₂⟩,⟨a₁,b₁⟩,
    ⟨a.g.coefficientIntegrable hv hg,a.h.coefficientIntegrable hv hh⟩,l⟩

namespace Family
variable {ι : Type} (f : Family ι J U V)

theorem capOfCard {m : ℕ} {B : ℝ} (hb : 0 ≤ B)
    (count : ∀ r, (f.labels.filter fun i => (f.atom i).pays r).card ≤ m)
    (price : ∀ i ∈ f.labels, (f.atom i).budget ≤ B) (r : Lattice.Raw) :
    f.preimage r ≤ m * B := by
  rw [preimage,← sum_filter]
  apply le_trans (sum_le_sum (fun i hi => price i (mem_filter.mp hi).1))
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast count r) hb

/-- When the six unit and rotation coordinates identify the label,
there is no preimage multiplicity. -/
theorem capOfInj {B : ℝ} (hb : 0 ≤ B)
    (inj : Set.InjOn (fun i => (f.atom i).code ((0,0),(0,0))) ↑f.labels)
    (price : ∀ i ∈ f.labels, (f.atom i).budget ≤ B) (r : Lattice.Raw) :
    f.preimage r ≤ B := by
  have count (z : Lattice.Raw) : (f.labels.filter fun i => (f.atom i).pays z).card ≤ 1 := by
    let reset (r : Lattice.Raw) : Lattice.Raw := {r with l₁ := 0,l₂ := 0,l₃ := 0,l₄ := 0}
    apply card_le_one.mpr
    intro i hi k hk
    obtain ⟨i0,ei⟩ := mem_filter.mp hi
    obtain ⟨k0,ek⟩ := mem_filter.mp hk
    exact inj i0 k0 (congrArg reset (Eq.trans ei (Eq.symm ek)))
  simpa using f.capOfCard hb count price r

end Family
end Gap287.G41.Shift
end G41ShiftData

noncomputable section G41ShiftRaw

/-! Construct the normalized signed lattice at every Fourier shell
from the finite families of shifted products. All nonzero representatives
retain the original unit, rotations and integral translates. -/
namespace Gap287.G41.Shift
open Finset Trace TraceSum
open scoped Classical
set_option maxHeartbeats 3600000

structure Guards (s : Column.Sizes) (U V W : ℝ) : Prop where
  z : 64 ≤ s.Z
  hu : 1 ≤ U
  hv : 0 < V
  uw : U ≤ W
  vw : V ≤ W

def raised (s : Column.Sizes) (W : ℝ) (j : ℕ) (box : Box) : Box :=
  {box with
    H := box.b * max box.m box.n * Lattice.height s W j * s.R
    K := Lattice.height s W j * (box.b * min box.m box.n)}

variable {ι : Type} {s : Column.Sizes} {U V W : ℝ} {j : ℕ} {box : Box}

theorem widen (h : Guards s U V W) {e : Entry}
    (t : Lattice.Within (trim (raised s W j box) (Lattice.height s U j)) e) :
    Lattice.Within (raised s W j box) e := by
  have z := zero_le_one.trans s.zp
  have uw := h.uw
  have b : Lattice.height s U j ≤ Lattice.height s W j := by
    unfold Lattice.height Column.radius
    apply Nat.floor_mono
    gcongr
  have c : (trim (raised s W j box) (Lattice.height s U j)).K ≤ (raised s W j box).K :=
    Nat.mul_le_mul_right _ b
  exact ⟨t.1,t.2.1,t.2.2.1.trans c,t.2.2.2.trans c⟩

theorem Atom.support {a : Atom s.J U V} (h : Guards s U V W)
    (good : a.Valid box s.R) (ha : box.A ≤ 2*s.A) (mm : max box.m box.n ≤ 8 * min box.m box.n)
    {r : Lattice.Raw} (hit : r ∈ a.active j) :
    Lattice.Legal (raised s W j box) r ∧
    Lattice.Within (trim (raised s W j box) (Lattice.height s U j))
      (Lattice.code (raised s W j box) r) := by
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hit
  have l := good.legal
  have m := good.agree
  have xy : max (a.p.x:ℝ) a.p.y ≤ 2*s.A := by
    have l₁ : a.p.x ≤ 2*s.A := l.x.2.trans ha
    have l₂ : a.p.y ≤ 2*s.A := l.y.2.trans ha
    exact_mod_cast max_le l₁ l₂
  have le : a.u.m ≤ max box.m box.n := by rw [← m.first]; exact le_max_left ..
  have ri : a.v.m ≤ max box.m box.n := by rw [← m.second]; exact le_max_right ..
  have su := calibrated (box := raised s W j box) (p := a.p) (u := a.u)
    h.z h.hu h.uw h.hv.le h.vw le mm m.base rfl xy good.upper.1
  have sv := calibrated (box := raised s W j box) (p := a.p) (u := a.v)
    h.z h.hu h.uw h.hv.le h.vw ri mm m.base rfl xy good.upper.2
  have non : piece a.g a.h a.p a.u a.v j t.1 t.2 ≠ 0 := by
    intro z
    exact (mem_filter.mp ht).2 (by rw [coefficient,z,mul_zero])
  have f : Matches (trim (raised s W j box) (Lattice.height s U j)) a.p a.u a.v :=
    ⟨m.base,m.first,m.second,m.r,m.s⟩
  exact ⟨⟨l.x,l.y,l.z,l.w,l.inv,l.i,l.j,l.left,l.right,l.small⟩,
    pieceWithin (by exact_mod_cast s.jp) (zero_lt_one.trans_le h.hu) h.hv f su sv non⟩

structure Block (ι : Type) (s : Column.Sizes) (U V W : ℝ) where
  guards : Guards s U V W
  initial : Lattice.Auxiliary s W 0
  family : Index → ℕ → Family ι s.J U V
  valid : ∀ i ∈ initial.set, ∀ q ∈ initial.qs i,
    (family i q).Valid (initial.boxes i q) s.A s.R s.G s.V

namespace Block
variable (d : Block ι s U V W)

def outer (j : ℕ) : Lattice.Auxiliary s W j where
  set := d.initial.set
  qs := d.initial.qs
  boxes := fun i q => raised s W j (d.initial.boxes i q)
  upper := d.initial.upper
  inner := d.initial.inner
  fixed := by
    intro i hi q hq
    obtain ⟨a,b,m,n,r,t,_⟩ := d.initial.fixed i hi q hq
    exact ⟨a,b,m,n,r,t,rfl,rfl⟩

theorem support (j : ℕ) {i : Index} (hi : i ∈ d.initial.set)
    {q : ℕ} (hq : q ∈ d.initial.qs i)
    {r : Lattice.Raw} (hr : r ∈ (d.family i q).points j) :
    let p := (d.outer j).boxes i q
    Lattice.Legal p r ∧
    Lattice.Within (trim p (Lattice.height s U j)) (Lattice.code p r) ∧
    s.A^2 * r.x.gcd r.y ≤ r.x*r.y*s.G := by
  obtain ⟨k,hk,hit⟩ := mem_biUnion.mp hr
  have b := d.valid i hi q hq
  obtain ⟨legal,within⟩ := Atom.support d.guards (b.localData k hk)
    (d.initial.fixed i hi q hq).1.le (rotationCaps d.initial hi hq) hit
  refine ⟨legal,within,?_⟩
  obtain ⟨t,_,rfl⟩ := mem_image.mp hit
  exact b.factors k hk

/-- Normalize only for the old Band interface. The next identity
undoes the scalar before any estimate on the sum. -/
def band (j : ℕ) : Lattice.Layer s W j where
  toAuxiliary := d.outer j
  points := fun i q => (d.family i q).points j
  value := fun i q r => (d.family i q).weight j r / factor U j
  support := by
    intro i hi q hq r hr
    obtain ⟨l,t,p⟩ := d.support j hi hq hr
    exact ⟨l,widen d.guards t,p⟩
  decay := by
    intro i hi q hq r _
    have hu := zero_lt_one.trans_le d.guards.hu
    exact normalize hu ((d.family i q).weightBound (d.valid i hi q hq)
      (by exact_mod_cast s.jp) hu d.guards.hv s.rp j r)

theorem tight (j : ℕ) : Tight (d.band j) U := by
  intro i hi q hq r hr
  exact (d.support j hi hq hr).2.1

end Block
end Gap287.G41.Shift
end G41ShiftRaw

noncomputable section G41ShiftReturn

/-! From the two independent shift integrals at each labelled unit to
the geometric estimate. This step uses the stronger joint-lift gain. -/
namespace Gap287.G41.Shift.Block
open Finset Trace TraceSum
set_option maxHeartbeats 3000000

variable {ι : Type} {s : Column.Sizes} {U V W C x : ℝ} {k : ℕ}
  (d : Block ι s U V W)

def value : ℂ :=
  ∑ i ∈ d.initial.set, ∑ q ∈ d.initial.qs i, (d.family i q).amount (d.initial.boxes i q)

theorem scaled (j : ℕ) :
    factor U j * (d.band j).sum =
      ∑ i ∈ d.initial.set, ∑ q ∈ d.initial.qs i, ∑ r ∈ (d.family i q).points j,
        (d.family i q).weight j r / Atom.divisor (d.initial.boxes i q) r := by
  have hp := zero_lt_one.trans_le d.guards.hu
  have nf : factor U j ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_factor]; positivity)
  rw [Lattice.Layer.sum,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro q _
  rw [mul_sum]
  apply sum_congr rfl
  intro r _
  change factor U j * ((d.family i q).weight j r / factor U j /
    Atom.divisor (d.initial.boxes i q) r) = _
  rw [← mul_div_assoc,mul_div_cancel₀ _ nf]

theorem series :
    HasSum (fun j => factor U j * (d.band j).sum) d.value := by
  simp_rw [d.scaled]
  unfold value
  apply hasSum_sum
  intro i hi
  apply hasSum_sum
  intro q hq
  exact (d.family i q).series (d.valid i hi q hq) d.guards.hv

/-- The two-shift geometric bound retains the complete trace divisor
and all overlap charges. No choice of signs is built into the kernels. -/
theorem bound (cp : 1 ≤ C) (gain : (s.F:ℝ)*s.B*s.Q^2*s.D^4 ≤ C*s.J^2)
    (g : Lattice.Scale s k x) :
    ‖d.value‖ ≤ 2 * (Lift.price (Lift.dataShape s C cp gain) * U^4 * W^(67/32:ℝ)) := by
  rw [← d.series.tsum_eq]
  exact (summed cp gain g d.guards.hu (d.guards.hu.trans d.guards.uw) d.band d.tight).2.2

theorem boundOfShape {a : Lift.Shape} {first : a.F^2 ≤ a.A} {mixed : a.F*a.J ≤ a.A}
    (b : Block ι (a.column first mixed) U V W) (g : Lattice.Scale (a.column first mixed) k x) :
    ‖b.value‖ ≤ 2 * (Lift.price a * U^4 * W^(67/32:ℝ)) :=
  b.bound a.cp a.gain g

end Gap287.G41.Shift.Block
end G41ShiftReturn
