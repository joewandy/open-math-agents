import G41FourierTile
import G41DivisorForm
import G41FourierSlices
import G41FourierPrice
import G41ClassicalPhysical
import G41FourierMask

noncomputable section G41DetectLine

/-! Keep the two products and their factor labels with each
unnormalised determinant. No reduced level ever replaces a label. -/
namespace Gap287.G41.Detector
open Finset Gap287.G41.Norm
open scoped Classical
set_option maxHeartbeats 2900000

structure Line (Δ : ℕ) (α : ℤ) where
  x : ℕ
  y : ℕ
  u : ℕ
  v : ℕ
  q : ℕ
  d₁ : ℕ
  d₂ : ℕ
  t : ℕ
  left : ℕ
  right : ℕ
  ldiv : left ∣ x
  rdiv : right ∣ y
  qunit : q.Coprime (x.gcd y)
  f : Rectangle
  xp : 0 < x
  yp : 0 < y
  up : 0 < u
  vp : 0 < v
  qp : 0 < q
  dp : 0 < d₁
  ep : 0 < d₂
  tp : 0 < t
  hp : 0 < Δ
  unit : (x.gcd y).Coprime (d₁*d₂)
  eq : x.gcd y * (u*v) = Δ*x*y

namespace Line
variable {Δ : ℕ} {α : ℤ} (a : Line Δ α)

def atMod (c : ℕ+) : Block where
  x := a.x
  y := a.y
  b := Δ*c
  q := Δ*a.q
  D := a.d₁*a.d₂
  G := a.x.gcd a.y
  M := a.u*a.v*c
  a := α*a.t
  xp := a.xp
  yp := a.yp
  bp := Nat.mul_pos a.hp c.pos
  qp := Nat.mul_pos a.hp a.qp
  dp := Nat.mul_pos a.dp a.ep
  gp := Nat.gcd_pos_of_pos_left _ a.xp
  mp := Nat.mul_pos (Nat.mul_pos a.up a.vp) c.pos
  gcd := rfl
  unit := a.unit
  level := by rw [← mul_assoc,a.eq];ring

def product := (a.x,a.y)
def tri (h l : ℤ) : Spacing.Triple := ⟨h,l,a.d₁*a.d₂⟩
def raw (h l : ℤ) : Term :=
  ⟨a.product,a.t,a.tri h l,a.left,a.right,a.d₁,a.q,a.u,a.v⟩

theorem rescale (h l : ℤ) :
    (a.atMod 1).det h l = (a.x.gcd a.y:ℤ) *
      ((Spacing.b₀ a.product:ℤ)*h - (Spacing.a₀ a.product:ℤ)*l) := by
  have x : Spacing.g₀ a.product * Spacing.a₀ a.product = a.x :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have y : Spacing.g₀ a.product * Spacing.b₀ a.product = a.y :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  change h*(a.y:ℤ) - l*(a.x:ℤ) = (Spacing.g₀ a.product:ℤ)*_
  conv_lhs =>
    rw [← x,← y]
  push_cast
  ring

theorem integer {h l : ℤ} (p : (a.atMod 1).active h l) :
    ∃ k : ℤ, Spacing.Eqn (Spacing.a₀ a.product) (Spacing.b₀ a.product)
       (a.q*k) (a.tri h l) := by
  have w : ((a.q*(a.d₁*a.d₂):ℕ):ℤ) ∣ (a.atMod 1).det h l := by
    apply dvd_trans _ p
    exact Int.ofNat_dvd.mpr (Nat.mul_dvd_mul_right (dvd_mul_left a.q Δ) _)
  rw [a.rescale] at w
  have cp : IsCoprime ((a.q*(a.d₁*a.d₂):ℕ):ℤ) (a.x.gcd a.y) :=
    (a.qunit.mul_left a.unit.symm).isCoprime
  obtain ⟨k,hk⟩ := cp.dvd_of_dvd_mul_left w
  use k
  change (Spacing.b₀ a.product:ℤ)*h - (Spacing.a₀ a.product:ℤ)*l = a.q*k*(↑(a.d₁*a.d₂:ℕ):ℤ)
  rw [hk,Nat.cast_mul,mul_right_comm]

theorem idn {h l : ℤ} (p : (a.atMod 1).active h l) :
    index α (a.raw h l) = (a.u,a.v,(a.atMod 1).output h l) ∧
    Spacing.Eqn (Spacing.a₀ a.product) (Spacing.b₀ a.product)
      (det a.product (a.tri h l)) (a.tri h l) ∧ a.q ∣ (det a.product (a.tri h l)).natAbs := by
  obtain ⟨k,e⟩ := a.integer p
  have x := divided e (Nat.mul_pos a.dp a.ep)
  have gp := (a.atMod 1).gp
  have dp := (a.atMod 1).dp
  refine ⟨?_,by rwa [x],by rw [x,Int.natAbs_mul,Int.natAbs_natCast];exact dvd_mul_right ..⟩
  have t : (a.atMod 1).det h l =
      (a.q:ℤ)*k * (((a.atMod 1).G:ℤ)*(a.atMod 1).D) := by
    rw [a.rescale]
    change _ * ((Spacing.b₀ a.product:ℤ)*(a.tri h l).h -
      (Spacing.a₀ a.product:ℤ)*(a.tri h l).k) = _
    rw [show (Spacing.b₀ a.product:ℤ)*(a.tri h l).h -
      (Spacing.a₀ a.product:ℤ)*(a.tri h l).k = _ from e]
    change _ = _ * ((a.x.gcd a.y:ℤ)*(a.tri h l).d)
    ring
  dsimp only [raw,index]
  rw [x,Block.output,t,Int.mul_ediv_cancel _ (by positivity)]
  rfl

theorem overlap : a.x ∣ a.u*a.v ∧ a.y ∣ a.u*a.v := by
  have g := Nat.gcd_pos_of_pos_left a.y a.xp
  constructor
  · obtain ⟨k,hk⟩ := Nat.gcd_dvd_right a.x a.y
    refine ⟨Δ*k,Nat.eq_of_mul_eq_mul_left g ?_⟩
    rw [a.eq]
    exact (congrArg (Δ*a.x * ·) hk).trans (by ring)
  obtain ⟨k,hk⟩ := Nat.gcd_dvd_left a.x a.y
  refine ⟨Δ*k,Nat.eq_of_mul_eq_mul_left g ?_⟩
  rw [a.eq]
  rw [mul_right_comm Δ]
  exact (congrArg (Δ*a.y * ·) hk).trans (by ring)

theorem actual {h l : ℤ} (p : (a.atMod 1).active h l) (u : (a.atMod 1).output h l ≠ 0) :
    Actual Δ α (a.raw h l) := by
  obtain ⟨f,e,r⟩ := a.idn p
  exact ⟨⟨a.xp,a.yp,Nat.mul_pos a.dp a.ep,a.hp⟩,
    ⟨a.ldiv,a.rdiv,dvd_mul_right ..⟩,r,e,
    (mul_comm _ _).trans a.eq,a.overlap,
    by rw [f];exact Int.natAbs_ne_zero.mpr u⟩

end Line
open Line

end Gap287.G41.Detector
end G41DetectLine

noncomputable section G41DetectChart

/-! The signed coefficient table before spectral summation.
A row fixes every arithmetic label except the two Fourier indices.
Changing the geometric multiplier never changes the table. -/
namespace Gap287.G41.Detector
open Erdos287 Erdos287.ClassicalDI ClassicalTransfer Gap287.Signed
open Finset DIAverage DIMellin
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3100000

namespace Line
variable {Δ : ℕ} {α : ℤ} (a : Line Δ α)

def unitData (j : ℕ) (c : ℕ+) := Slices.data j (a.atMod c) a.f

def entry (j : ℕ) (n : ℕ) := (a.unitData j 1).vec n

theorem independence (j : ℕ) (c : ℕ+) (n : ℕ) :
    (a.unitData j c).vec n = a.entry j n := rfl

def phaseFrame (j : ℕ) (c : ℕ+) : Shift.Frame :=
  ⟨a.x,a.y,Δ*c,a.x.gcd a.y,Slices.T j,a.xp,a.yp,Nat.mul_pos a.hp c.pos,
     Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left _ a.xp),Slices.pos j⟩

theorem here (j : ℕ) (c : ℕ+) (b : Bool) (w : Weight) :
    ((a.unitData j c).applyPhase b w).Here (a.phaseFrame j c) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩
end Line

structure Chart (Δ : ℕ) (α : ℤ) where
  ι : Type
  set : Finset ι
  row : ι → Line Δ α

namespace Chart
variable {Δ : ℕ} {α : ℤ} (L : Chart Δ α) {U V : ℝ}

def atPair (u v : ℕ) := L.set.filter fun i => (L.row i).u = u ∧ (L.row i).v = v

def coeff (j : ℕ) (u v n : ℕ) := ∑ i ∈ L.atPair u v, (L.row i).entry j n

def bundle (j : ℕ) (q : coprimeDyadicPairs U V) (c : ℕ+) : Bundle (Slices.T j) where
  ι := L.ι
  labels := L.atPair q.val.val.1 q.val.val.2
  data := fun i => (L.row i).unitData j c
  size := fun _ => rfl
  support := fun _ _ => Slices.data_support _ _ _

def sys (j : ℕ) (U V W : ℝ) :
    System (Slices.T j) W (fun q : coprimeDyadicPairs U V => L.coeff j q.val.val.1 q.val.val.2) where
  pos := Slices.pos j
  rows := L.bundle j
  column := fun _ _ _ _ _ => rfl

def weights (j : ℕ) (U V W t ω : ℝ) : (L.sys j U V W).Phases t ω where
  data := fun _ _ => ⟨fun b _ => Slices.weigh j b t ω,fun b _ => Slices.used j _ _ b t ω⟩

def dictionary (j : ℕ) : Table := fun u v w => L.coeff j u v w.natAbs

theorem compatibility (j : ℕ) (U V : ℝ) (b : Bool) :
    array U V b (L.dictionary j) =
      (fun q : coprimeDyadicPairs U V => L.coeff j q.val.val.1 q.val.val.2) := by
  funext q n
  rw [array_apply]
  cases b <;> simp [dictionary,signed]

theorem joint (j : ℕ) (U V W H : ℝ) (b : Bool)
    (charge : ∀ t ω : ℝ, Nonempty ((L.weights j U V W t ω).Ledger H)) :
    ∃ sys : System (Slices.T j) W (array U V b (L.dictionary j)), ∀ t ω : ℝ,
      ∃ d : sys.Phases t ω, Nonempty (d.Ledger H) := by
  rw [L.compatibility]
  exact ⟨L.sys j U V W,fun t ω => ⟨L.weights j U V W t ω,charge t ω⟩⟩
end Chart
open Line Chart

end Gap287.G41.Detector
end G41DetectChart

noncomputable section G41DetectTicket

/-! Track the Fourier indices of one level in the signed output table.
Only rows with a nonzero weight at their own divided determinant
are needed for the spacing estimate. -/
namespace Gap287.G41.Detector.Chart
open Finset Gap287.G41.Norm Gap287.Signed
open scoped Classical
attribute [local instance high] Gap287.G41.Norm.decTarget
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {Δ : ℕ} {α : ℤ} (L : Chart Δ α)

abbrev Address := Σ _ : L.ι, ℤ × ℤ

def pairs (r : L.ι) := (L.row r).f.I ×ˢ (L.row r).f.K
def all : Finset L.Address := L.set.sigma L.pairs

def point (a : L.Address) : Term := (L.row a.1).raw a.2.1 a.2.2
def value (a : L.Address) := ((L.row a.1).atMod 1).output a.2.1 a.2.2
def pass (a : L.Address) := ((L.row a.1).atMod 1).active a.2.1 a.2.2
def coeffAt (j : ℕ) (a : L.Address) :=
  (L.row a.1).f.f a.2.1 * (L.row a.1).f.g a.2.2 *
    (Slices.taper j ((L.value a:ℝ) / Slices.T j) : ℂ)

def live (j : ℕ) :=
  L.all.filter fun a => L.pass a ∧ 0 < L.value a ∧ L.coeffAt j a ≠ 0

def terms (j : ℕ) := (L.live j).image L.point

def pay (j : ℕ) (r : Term) := ∑ a ∈ L.live j with L.point a = r, L.coeffAt j a

theorem kept {j : ℕ} {a : L.Address} (h : a ∈ L.live j) :
    a.1 ∈ L.set ∧ a.2.1 ∈ (L.row a.1).f.I ∧ a.2.2 ∈ (L.row a.1).f.K ∧
      L.pass a ∧ 0 < L.value a ∧ L.coeffAt j a ≠ 0 := by
  obtain ⟨h,t⟩ := mem_filter.mp h
  obtain ⟨a,b⟩ := mem_sigma.mp h
  obtain ⟨c,d⟩ := mem_product.mp b
  exact ⟨a,c,d,t⟩

theorem indexed {a : L.Address} (h : L.pass a) :
    index α (L.point a) = ((L.row a.1).u,(L.row a.1).v,L.value a) :=
  ((L.row a.1).idn h).1

theorem legitimate {j : ℕ} {r : Term} (hr : r ∈ L.terms j) : Actual Δ α r := by
  obtain ⟨a,h,rfl⟩ := mem_image.mp hr
  obtain ⟨_,_,_,e,p,_⟩ := L.kept h
  exact (L.row a.1).actual e p.ne'

theorem charged (j : ℕ) (r : Target) :
    gathered (L.terms j) α (L.pay j) r =
      ∑ a ∈ L.live j with index α (L.point a) = r, L.coeffAt j a := by
  rw [gathered,sum_filter]
  let f := fun a => if index α (L.point a) = r then L.coeffAt j a else 0
  have eq (b : Term) : (if index α b = r then L.pay j b else 0) =
      ∑ a ∈ L.live j with L.point a = b, f a := by
    rw [pay,ite_sum_zero]
    apply sum_congr rfl
    intro a ha
    simp only [f,(mem_filter.mp ha).2]
  rw [sum_congr rfl (fun b _ => eq b)]
  rw [sum_fiberwise_of_maps_to (show ∀ a ∈ L.live j, L.point a ∈ L.terms j from
    fun _ ha => mem_image_of_mem _ ha),sum_filter]

theorem full (j u v n : ℕ) :
    L.coeff j u v n =
      ∑ a ∈ L.all, if L.pass a ∧ (L.row a.1).u = u ∧ (L.row a.1).v = v ∧ L.value a = (n:ℤ)
        then L.coeffAt j a else 0 := by
  rw [coeff,atPair,sum_filter,all,sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  rw [pairs,sum_product,Line.entry,Line.unitData,Slices.vec_exact]
  simp only [sum_mul,ite_mul,zero_mul,ite_sum_zero,pass,value,coeffAt]
  refine sum_congr rfl fun h _ => sum_congr rfl fun l _ => ?_
  by_cases p : (L.row i).u = u ∧ (L.row i).v = v
  · simp only [p,true_and,ite_true]
    split
    · next h => rw [h.2,Int.cast_natCast]
    · rfl
  rw [ite_eq_right p,ite_eq_right]
  exact fun e => p ⟨e.2.1,e.2.2.1⟩

theorem column (j u v : ℕ) {n : ℕ} (hn : 0 < n) :
    L.coeff j u v n = gathered (L.terms j) α (L.pay j) (u,v,n) := by
  rw [L.full,L.charged,sum_filter]
  let f := fun a : L.Address =>
    if L.pass a ∧ (L.row a.1).u = u ∧ (L.row a.1).v = v ∧ L.value a = (n:ℤ)
    then L.coeffAt j a else 0
  have h : ∑ a ∈ L.live j, f a = ∑ a ∈ L.all, f a := by
    apply sum_subset (filter_subset _ _)
    intro a ha x
    unfold f
    split
    · rename_i e
      by_contra nz
      have z : 0 < L.value a := by rw [e.2.2.2];exact_mod_cast hn
      exact x (mem_filter.mpr ⟨ha,e.1,z,nz⟩)
    rfl
  rw [← h]
  refine sum_congr rfl fun a ha => ?_
  have t := (L.kept ha).2.2.2.1
  simp only [f,L.indexed t,Prod.mk.injEq,t,true_and]

theorem original_energy (T U V : ℝ) (j : ℕ) (b : Bool) :
    energy T U V b (L.dictionary j) =
      energy T U V false (table (L.terms j) α (L.pay j)) := by
  have inj (w : Bool) : Function.Injective (signed w) := by
    intro p q e
    cases w <;> simpa [signed] using e
  unfold energy
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  rw [sum_image (inj b).injOn,sum_image (inj false).injOn]
  refine sum_congr rfl fun n hn => ?_
  have p := (mem_Icc.mp (mem_filter.mp hn).1).1
  have e : (signed b n).natAbs = n := by cases b <;> simp [signed]
  rw [dictionary,e,L.column j _ _ p]
  rfl

end Gap287.G41.Detector.Chart
end G41DetectTicket

noncomputable section G41DetectCost

/-! Repeated parameter labels are charged by their actual total weight
or by the number of labels and one uniform envelope. This controls the
energy of the same table used in the trace comparison. -/
namespace Gap287.G41.Detector.Chart
open Finset Gap287.G41.Norm Gap287.Signed Spacing
open scoped Classical
set_option maxHeartbeats 3100000

variable {Δ : ℕ} {α : ℤ} (L : Chart Δ α)

def mark (i : L.ι) := (L.row i).raw 0 0

theorem identity {a b : L.Address} (h : L.point a = L.point b) :
    L.mark a.1 = L.mark b.1 ∧ a.2 = b.2 := by
  have q := congrArg Term.w h
  have z := congrArg (fun t : Term => {t with w := ⟨0,0,t.w.d⟩}) h
  exact ⟨z,Prod.ext (congrArg Triple.h q) (congrArg Triple.k q)⟩

def Multiplicity (m : ℕ) : Prop :=
  ∃ label : L.ι → Fin m, ∀ i ∈ L.set, ∀ k ∈ L.set, L.mark i = L.mark k →
    label i = label k → i = k

theorem counted {m : ℕ} (p : L.Multiplicity m) (j : ℕ) (r : Term) :
    ((L.live j).filter fun a => L.point a = r).card ≤ m := by
  obtain ⟨f,h⟩ := p
  rw [← Fintype.card_fin m,← card_univ]
  apply card_le_card_of_injOn (fun i : L.Address => f i.1)
  · exact fun i _ => mem_univ _
  rintro ⟨i,t⟩ a ⟨k,u⟩ b w
  obtain ⟨a₁,a₂⟩ := mem_filter.mp a
  obtain ⟨b₁,b₂⟩ := mem_filter.mp b
  obtain ⟨eq,e⟩ := L.identity (a₂.trans b₂.symm)
  have hi : i = k := h i (L.kept a₁).1 k (L.kept b₁).1 eq w
  change t = u at e
  subst k u
  rfl

theorem fees {m : ℕ} (p : L.Multiplicity m) {j : ℕ} {H : ℝ} (hp : 0 ≤ H)
    (b : ∀ a ∈ L.live j, ‖L.coeffAt j a‖ ≤ H) (r : Term) :
    ‖L.pay j r‖ ≤ m*H := by
  unfold pay
  apply (norm_sum_le _ _).trans
  apply (sum_le_card_nsmul _ _ H (fun a ha => b a (mem_filter.mp ha).1)).trans
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (L.counted p j r)) hp

variable {P : Finset Products} {J R F H A G K : ℝ}
    {C τ m : ℕ}

theorem energy_paid (T U V : ℝ) (j : ℕ) (b : Bool)
    (d : Prepared Δ α (L.terms j) P J R F C)
    (g : Paid Δ α (L.terms j) P J τ)
    (p : L.Multiplicity m) (hp : 0 ≤ H) (price : ∀ a ∈ L.live j, ‖L.coeffAt j a‖ ≤ H)
    (apos : 0 < A) (gpos : 1 ≤ G) (kpos : 0 < K)
    (bp : ∀ x ∈ P, Spacing.Block A G K x) (fp : 0 ≤ F)
    (jp : 1 ≤ J) (lp : 0 < R) (cp : 0 < C) (length : J*R ≤ A) :
    energy T U V b (L.dictionary j) ≤
      16*K^3*(1+2*(C:ℝ)^2*K)*C*((m:ℝ)*H)^2*(τ:ℝ)^16*F*A^2*J^2*(1+Real.log J) := by
  rw [L.original_energy]
  exact bound_energy _ _ _ _ _ _ _ d g (fun r _ => L.fees p hp price r)
    apos gpos kpos bp fp jp lp cp length

end Gap287.G41.Detector.Chart
end G41DetectCost

noncomputable section G41DetectExpand

/-! Collapse the signed coefficient dictionary back onto the
individual determinant pairs, keeping each complete physical kernel. -/
namespace Gap287.G41.Detector.Chart
open Gap287.Signed Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

variable {Δ : ℕ} {α : ℤ} (L : Chart Δ α) {U V : ℝ}

def firstLevel (a : L.Address) : ℕ+ := ⟨(L.row a.1).u,(L.row a.1).up⟩
def lastLevel (a : L.Address) : ℕ+ := ⟨(L.row a.1).v,(L.row a.1).vp⟩

def Located (U V : ℝ) := ∀ i ∈ L.set,
  (⟨(L.row i).u,(L.row i).up⟩:ℕ+) ∈ posWin U ∧
    (⟨(L.row i).v,(L.row i).vp⟩:ℕ+) ∈ posWin V

def kernel (D C : ℝ) (u v : ℕ+) (w : ℤ) :=
  ∑ c ∈ (Icc (1 : ℕ) ⌈5*C⌉₊).subtype (0 < ·), original D C u v c w

def fee (D C : ℝ) (b : Bool) (a : L.Address) :=
  kernel D C (L.firstLevel a) (L.lastLevel a) (signed b (L.value a).natAbs)

def enabled (a : L.Address) (u v : ℕ+) (n : ℕ) :=
  L.pass a ∧ (L.row a.1).u = u ∧ (L.row a.1).v = v ∧ L.value a = (n:ℤ)

def cell (j : ℕ) (b : Bool) (D C : ℝ) (a : L.Address) (u v : ℕ+) (n : ℕ) :=
  if L.enabled a u v n then L.coeffAt j a * kernel D C u v (signed b n) else 0

theorem expand (j : ℕ) (b : Bool) (D C U V : ℝ) :
    physical D C (Slices.T j) U V b (L.dictionary j) =
      ∑ a ∈ L.all, ∑ u ∈ posWin U, ∑ v ∈ posWin V, ∑ n ∈ win (Slices.T j),
        L.cell j b D C a u v n := by
  have inj : Function.Injective (signed b) := by
    intro x y e
    cases b <;> simpa [signed] using e
  rw [physical,sum_comm (s:=L.all)]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm (s:=L.all)]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_image inj.injOn,sum_comm (s:=L.all)]
  refine sum_congr rfl fun n _ => ?_
  have e : (signed b n).natAbs = n := by cases b <;> simp [signed]
  rw [← mul_sum,dictionary,e,L.full,sum_mul]
  apply sum_congr rfl
  intro a _
  simp only [cell,enabled,kernel,ite_mul,zero_mul]

theorem cell_sum (a : L.Address) (v : a ∈ L.all) (h : L.Located U V)
    (j : ℕ) (b : Bool) (D C : ℝ) :
    ∑ u ∈ posWin U, ∑ z ∈ posWin V, ∑ n ∈ win (Slices.T j), L.cell j b D C a u z n =
      if L.pass a then L.coeffAt j a * L.fee D C b a else 0 := by
  by_cases x : L.pass a
  · rw [ite_eq_left x]
    by_cases y : L.coeffAt j a = 0
    · simp [cell,y]
    have r : Slices.taper j ((L.value a:ℝ) / Slices.T j) ≠ 0 := by
      intro z
      exact y (by rw [coeffAt,z,Complex.ofReal_zero,mul_zero])
    obtain ⟨n,hn,e⟩ := Slices.support r
    have f : n ∈ win (Slices.T j) := hn
    have g := h a.1 (mem_sigma.mp v).1
    rw [sum_eq_single_of_mem (L.firstLevel a) g.1]
    · rw [sum_eq_single_of_mem (L.lastLevel a) g.2]
      · rw [sum_eq_single_of_mem n f]
        · unfold cell
          rw [ite_eq_left (show L.enabled a (L.firstLevel a) (L.lastLevel a) n from
            ⟨x,rfl,rfl,e⟩),fee,e,Int.natAbs_natCast]
        intro m _ ne
        apply ite_eq_right
        intro p
        exact ne (Int.ofNat_inj.mp (p.2.2.2.symm.trans e))
      intro z _ ne
      refine sum_eq_zero fun m _ => ite_eq_right (fun p => ne ?_)
      exact Subtype.ext p.2.2.1.symm
    intro u _ ne
    refine sum_eq_zero fun z _ => sum_eq_zero fun m _ => ite_eq_right (fun p => ne ?_)
    exact Subtype.ext p.2.1.symm
  simp [cell,enabled,x]

end Gap287.G41.Detector.Chart
end G41DetectExpand

noncomputable section G41DetectGather

/-! The sum over all nonzero outputs of one sign is a sum of
complete physical blocks. Windows above the last possible output
are never charged. -/
namespace Gap287.G41.Detector.Chart
open Gap287.Signed Finset
open scoped Classical
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false

variable {Δ : ℕ} {α : ℤ} (L : Chart Δ α) {U V W : ℝ}

def valueBound (W : ℝ) := ∀ a ∈ L.all, L.pass a → (L.value a:ℝ) ≤ W

def plain (a : L.Address) :=
  (L.row a.1).f.f a.2.1 * (L.row a.1).f.g a.2.2

def aggregate (b : Bool) (D C : ℝ) :=
  ∑ a ∈ L.all, if L.pass a ∧ 0 < L.value a then L.plain a * L.fee D C b a else 0

theorem recover (b : Bool) (D C : ℝ) (h : L.Located U V)
    (p : 1 ≤ W) (v : L.valueBound W) :
    L.aggregate b D C =
      ∑ j ∈ Slices.layers W, physical D C (Slices.T j) U V b (L.dictionary j) := by
  have y (j : ℕ) : physical D C (Slices.T j) U V b (L.dictionary j) =
      ∑ a ∈ L.all, if L.pass a then L.coeffAt j a * L.fee D C b a else 0 := by
    rw [L.expand]
    exact sum_congr rfl fun a ha => L.cell_sum a ha h j b D C
  simp_rw [y]
  rw [aggregate,sum_comm (t:=L.all)]
  apply sum_congr rfl
  intro a ha
  by_cases r : L.pass a
  · simp only [r,ite_true,true_and]
    by_cases g : 0 < L.value a
    · have i : (1:ℝ) ≤ L.value a := by exact_mod_cast (show 1 ≤ L.value a by omega)
      have m := (v a ha r).trans (Slices.stop_spec p).2.le
      rw [ite_eq_left g,← sum_mul]
      simp only [coeffAt,Slices.layers,← mul_sum,← Complex.ofReal_sum,
        Slices.partition _ i m,Complex.ofReal_one,mul_one,plain]
    rw [ite_eq_right g]
    symm
    apply sum_eq_zero
    intro j _
    have k : (L.value a:ℝ) ≤ 0 := by exact_mod_cast (le_of_not_gt g)
    have z : (L.value a:ℝ)/Slices.T j ≤ 1/2 :=
      (div_nonpos_of_nonpos_of_nonneg k (Slices.pos j).le).trans (by norm_num)
    rw [coeffAt,Slices.left z,Complex.ofReal_zero,mul_zero,zero_mul]
  simp [r]

theorem sum_bound (b : Bool) (D C : ℝ) (h : L.Located U V)
    (p : 1 ≤ W) (v : L.valueBound W) {H : ℝ} (hp : 0 ≤ H)
    (g : ∀ j ∈ Slices.layers W,
      ‖physical D C (Slices.T j) U V b (L.dictionary j)‖ ≤ H) :
    ‖L.aggregate b D C‖ ≤ (1+3*Real.log W)*H := by
  rw [L.recover b D C h p v]
  apply (norm_sum_le _ _).trans
  apply (sum_le_card_nsmul _ _ H g).trans
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Slices.count p) hp

end Gap287.G41.Detector.Chart
end G41DetectGather
