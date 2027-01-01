import G41Bridge
import G41Divisors
import Mathlib.Analysis.Complex.Basic
import Assemble

noncomputable section G41Norm

/-! Keep all splittings before applying the spacing bound, with a
uniform bound on their multiplicity from the original determinant. -/
namespace Gap287.G41.Norm
open Finset Spacing
open scoped Classical
set_option maxHeartbeats 3000000

abbrev Target := ℕ × ℕ × ℤ

local instance (priority := high) decTarget : DecidableEq Target :=
  inferInstanceAs (DecidableEq (ℕ × ℕ × ℤ))

def modulus (y : Target) := y.1 * y.2.1
def output (y : Target) := y.2.2.natAbs

/-- Fix Δ and α on the block. A supplied first factor determines the
second in each of the three products. Keep both levels in the key. -/
@[ext] structure Term where
  p : Products
  t : ℤ
  w : Triple
  left : ℕ
  right : ℕ
  d₁ : ℕ
  q : ℕ
  u : ℕ
  v : ℕ
  deriving DecidableEq

def det (p : Products) (w : Triple) := residual (a₀ p) (b₀ p) (pair w) / (w.d:ℤ)
def index (α : ℤ) (a : Term) : Target := (a.u,a.v,α*a.t*det a.p a.w)

def box (Δ : ℕ) (p : Products) := Δ*p.1*p.2
def parts (a : Term) := (a.left,a.right,a.d₁,a.q,a.u,a.v)
def codes (Δ : ℕ) (p : Products) (w : Triple) := p.1.divisors ×ˢ p.2.divisors ×ˢ
  w.d.divisors ×ˢ (det p w).natAbs.divisors ×ˢ (box Δ p).divisors ×ˢ (box Δ p).divisors

structure Actual (Δ : ℕ) (α : ℤ) (a : Term) : Prop where
  nonzero : 0 < a.p.1 ∧ 0 < a.p.2 ∧ 0 < a.w.d ∧ 0 < Δ
  factors : a.left ∣ a.p.1 ∧ a.right ∣ a.p.2 ∧ a.d₁ ∣ a.w.d
  divides : a.q ∣ (det a.p a.w).natAbs
  equation : Eqn (a₀ a.p) (b₀ a.p) (det a.p a.w) a.w
  reduced : a.u * a.v * g₀ a.p = box Δ a.p
  overlap : a.p.1 ∣ a.u * a.v ∧ a.p.2 ∣ a.u * a.v
  positive : output (index α a) ≠ 0

variable {Δ : ℕ} {α : ℤ} {a : Term}
theorem nz (h : Actual Δ α a) :
    det a.p a.w ≠ 0 ∧ α*a.t ≠ 0 ∧ 0 < box Δ a.p ∧ modulus (index α a) ≠ 0 := by
  have x := Int.natAbs_ne_zero.mp h.positive
  change α*a.t*det a.p a.w ≠ 0 at x
  obtain ⟨l,r,d,dp⟩ := h.nonzero
  have b : 0 < box Δ a.p := by unfold box; positivity
  exact ⟨right_ne_zero_of_mul x,left_ne_zero_of_mul x,b,
    left_ne_zero_of_mul (show a.u * a.v * g₀ a.p ≠ 0 by rw [h.reduced]; exact b.ne')⟩

theorem parts_mem (h : Actual Δ α a) : parts a ∈ codes Δ a.p a.w := by
  have b := (nz h).2.2.1
  have c : a.u*a.v ∣ box Δ a.p := ⟨_,h.reduced.symm⟩
  simp only [parts,codes,mem_product,Nat.mem_divisors]
  exact ⟨⟨h.factors.1,h.nonzero.1.ne'⟩,⟨h.factors.2.1,h.nonzero.2.1.ne'⟩,
    ⟨h.factors.2.2,h.nonzero.2.2.1.ne'⟩,⟨h.divides,Int.natAbs_ne_zero.mpr (nz h).1⟩,
    ⟨(dvd_mul_right ..).trans c,b.ne'⟩,⟨(dvd_mul_left ..).trans c,b.ne'⟩⟩

theorem forget (h : Actual Δ α a) :
    a.p.1 ∣ modulus (index α a) ∧ a.p.2 ∣ modulus (index α a) ∧
    a.t.natAbs ∣ output (index α a) :=
  ⟨h.overlap.1,h.overlap.2,Int.natAbs_dvd_natAbs.mpr (dvd_mul_of_dvd_left (dvd_mul_left ..) _)⟩

theorem divided {p : Products} {w : Triple} {l : ℤ} (h : Eqn (a₀ p) (b₀ p) l w)
    (pos : 0 < w.d) : det p w = l := by
  change ((b₀ p:ℤ)*w.h - (a₀ p:ℤ)*w.k) / w.d = l
  rw [show (b₀ p:ℤ)*w.h - (a₀ p:ℤ)*w.k = l*w.d from h,
    Int.mul_ediv_cancel _ (by positivity)]

section
open Projection Bridge
variable {p : Base} {r r' : Row} {s : Split} {x y D : ℕ}

def term (p : Base) (r r' : Row) (s : Split) (x y D : ℕ) : Term :=
  ⟨(x,y),p.t,⟨r.h,r'.h,D⟩,r.a₁.natAbs,r'.a₁.natAbs,p.d₁.natAbs,p.q.natAbs,
    (s.U p).natAbs,s.V.natAbs⟩

theorem fromRows (h : Retain p r) (h' : Retain p r') (f : Factors s r r')
    (hx : r.a = x) (hy : r'.a = y) (hd : p.d₁*p.d₂ = D)
    (pp : 0 < x ∧ 0 < y ∧ 0 < D ∧ p.Δ ≠ 0)
    (hg : IsCoprime (p.q*p.Δ) s.G)
    (pos : 0 < s.G) (hgc : r.a.gcd r'.a = s.G.natAbs)
    (hn : r.h*r'.a-r'.h*r.a ≠ 0) (hat : p.α*p.t ≠ 0) :
    Actual p.Δ.natAbs p.α (term p r r' s x y D) ∧
    (index p.α (term p r r' s x y D)).2.2 = p.α*p.t*s.det r r' := by
  obtain ⟨xp,yp,dp,de⟩ := pp
  have hp : p.d₁*p.d₂ ≠ 0 := by rw [hd];positivity
  obtain ⟨eq,ne,dv,l,rgt,_,nz0⟩ := toSpacing h h' f hx hy hd hp hg pos hgc hn hat
  have e := divided (p := (x,y)) (w := ⟨r.h,r'.h,D⟩) eq dp
  have first : ∀ {u v : ℤ} {t : ℕ}, u*v = t → u.natAbs ∣ t := by
    intro u v t ht
    have a := Int.natAbs_dvd_natAbs.mpr (dvd_mul_right u v)
    rwa [ht,Int.natAbs_natCast] at a
  have m := congrArg Int.natAbs (Projection.level p f).2.2.1
  rw [hx,hy,Int.gcd_eq_natAbs,Int.natAbs_natCast,Int.natAbs_natCast] at hgc
  rw [hx,hy] at m
  simp only [Int.natAbs_mul,Int.natAbs_natCast,← hgc] at m
  simp only [Int.natAbs_mul] at l rgt
  have div : p.q.natAbs ∣ (s.det r r').natAbs :=
    Int.natAbs_dvd_natAbs.mpr ((dvd_mul_right ..).trans dv)
  have ee : index p.α (term p r r' s x y D) =
      ((s.U p).natAbs,s.V.natAbs,p.α*p.t*s.det r r') := by
    simp only [index,term,e]
  rw [ee]
  refine ⟨⟨⟨xp,yp,dp,Int.natAbs_pos.mpr de⟩,⟨first hx,first hy,first hd⟩,
    ?_,?_,m,⟨l,rgt⟩,?_⟩,rfl⟩
  · simpa only [term,e] using div
  · simpa only [term,e] using eq
  · rw [ee]; exact nz0
end

def rank {β : Type} [DecidableEq β] (s : Finset β) (b : β) :=
  if h : b ∈ s then (s.equivFin ⟨b,h⟩).val else 0

theorem ordinal {β : Type} [DecidableEq β] {s : Finset β} {b : β} (h : b ∈ s) :
    rank s b < s.card := by
  rw [rank,dite_eq_left h]
  exact Fin.isLt _

theorem faithful {β : Type} [DecidableEq β] {s : Finset β} {b c : β}
    (h : b ∈ s) (h' : c ∈ s) (eq : rank s b = rank s c) : b = c := by
  rw [rank,dite_eq_left h,rank,dite_eq_left h'] at eq
  exact congrArg Subtype.val (s.equivFin.injective (Fin.ext eq))

abbrev Key := Products × ℤ × ℕ
def key (Δ : ℕ) (a : Term) : Key := (a.p,a.t,rank (codes Δ a.p a.w) (parts a))

theorem recover {b : Term} (h : Actual Δ α a) (g : Actual Δ α b)
    (u : key Δ a = key Δ b) (z : a.w = b.w) : a = b := by
  have q := parts_mem h
  simp only [key,Prod.mk.injEq] at u
  obtain ⟨p,t,e⟩ := u
  change a.p = b.p at p
  change rank (codes Δ a.p a.w) (parts a) = rank (codes Δ b.p b.w) (parts b) at e
  rw [p,z] at q e
  have eq := faithful q (parts_mem g) e
  simp only [parts,Prod.mk.injEq] at eq
  exact Term.ext p t z eq.1 eq.2.1 eq.2.2.1 eq.2.2.2.1 eq.2.2.2.2.1 eq.2.2.2.2.2

variable {A G K F J L H : ℝ} {C τ : ℕ} {P : Finset Products} {S : Finset Term}

structure Prepared (Δ : ℕ) (α : ℤ) (S : Finset Term) (P : Finset Products)
    (J L F : ℝ) (C : ℕ) : Prop where
  raw : ∀ a ∈ S, Actual Δ α a
  membership : ∀ a ∈ S, a.p ∈ P ∧ a.t ∈ freq F
  frequencies : ∀ a ∈ S, pair a.w ∈ freq J ×ˢ freq J
  windows : ∀ a ∈ S, Window J L C a.w

/-- Uniform bound solely on divisors of integers inside the block. -/
structure Paid (Δ : ℕ) (α : ℤ) (S : Finset Term) (P : Finset Products) (J : ℝ) (τ : ℕ) : Prop where
  inputs : ∀ a ∈ S, a.p.1.divisors.card ≤ τ ∧ a.p.2.divisors.card ≤ τ ∧
    a.w.d.divisors.card ≤ τ ∧ (det a.p a.w).natAbs.divisors.card ≤ τ ∧
    (box Δ a.p).divisors.card ≤ τ
  targets : ∀ a ∈ S, (modulus (index α a)).divisors.card ≤ τ ∧
    (output (index α a)).divisors.card ≤ τ
  differences : ∀ p ∈ P, ∀ r ∈ freq J ×ˢ freq J,
      (residual (a₀ p) (b₀ p) r).natAbs.divisors.card ≤ τ

theorem preimages (g : Paid Δ α S P J τ) (h : a ∈ S) :
    (codes Δ a.p a.w).card ≤ τ^6 := by
  obtain ⟨ha,hb,hc,hd,he⟩ := g.inputs a h
  simp only [codes,card_product]
  calc
    _ ≤ τ*(τ*(τ*(τ*(τ*τ)))) := by gcongr
    _ = _ := by ring

theorem inBlock (d : Prepared Δ α S P J L F C) (g : Paid Δ α S P J τ)
    (h : a ∈ S) : key Δ a ∈ P ×ˢ freq F ×ˢ range (τ^6) :=
  mem_product.mpr ⟨(d.membership a h).1,mem_product.mpr ⟨(d.membership a h).2,
    mem_range.mpr ((ordinal (parts_mem (d.raw a h))).trans_le (preimages g h))⟩⟩

def group (S : Finset Term) (Δ : ℕ) (c : Key) := S.filter fun a => key Δ a = c
def triples (S : Finset Term) (Δ : ℕ) (c : Key) := (group S Δ c).image Term.w

theorem inj (d : Prepared Δ α S P J L F C) (c : Key) :
    Set.InjOn Term.w (group S Δ c) := by
  intro a ha b hb eq
  obtain ⟨a₀',k⟩ := mem_filter.mp ha
  obtain ⟨b₀',l⟩ := mem_filter.mp hb
  exact recover (d.raw _ a₀') (d.raw _ b₀') (k.trans l.symm) eq

instance : Nonempty Term := ⟨⟨(1,1),1,⟨1,1,1⟩,1,1,1,1,1,1⟩⟩

def pick (S : Finset Term) (Δ : ℕ) (c : Key) :=
  Function.invFunOn Term.w (↑(group S Δ c))

theorem onPoint (d : Prepared Δ α S P J L F C) {c : Key} (h : a ∈ group S Δ c) :
    pick S Δ c a.w = a := (inj d c).leftInvOn_invFunOn h

def slice (S : Finset Term) (Δ : ℕ) (α : ℤ) (z : Term → ℂ) (c : Key) : Slice Target ℂ where
  rows := triples S Δ c
  out := fun w => index α (pick S Δ c w)
  quot := fun y => y.2.2 / (α*c.2.1)
  weight := fun w => z (pick S Δ c w)

variable {z : Term → ℂ}
theorem valid (d : Prepared Δ α S P J L F C) (pay : ∀ a ∈ S, ‖z a‖ ≤ H) (c : Key) :
    Valid c.1 (S.image (index α)) J L C H (slice S Δ α z c) := by
  constructor
  · intro w hw
    obtain ⟨r,hr,rfl⟩ := mem_image.mp (show w ∈ triples S Δ c from hw)
    change index α (pick S Δ c r.w) ∈ _
    rw [onPoint d hr]
    exact mem_image_of_mem _ (mem_filter.mp hr).1
  · intro w hw
    obtain ⟨r,hr,rfl⟩ := mem_image.mp (show w ∈ triples S Δ c from hw)
    exact d.frequencies r (mem_filter.mp hr).1
  · intro w hw
    obtain ⟨r,hr,rfl⟩ := mem_image.mp (show w ∈ triples S Δ c from hw)
    obtain ⟨sr,eq⟩ := mem_filter.mp hr
    have g := d.raw _ sr
    have e : (slice S Δ α z c).quot ((slice S Δ α z c).out r.w) = det r.p r.w := by
      change (index α (pick S Δ c r.w)).2.2 / (α*c.2.1) = _
      rw [onPoint d hr,← eq]
      exact Int.mul_ediv_cancel_left _ (nz g).2.1
    rw [e,← eq]
    exact ⟨g.equation,(nz g).1,d.windows r sr⟩
  · intro w hw
    obtain ⟨r,hr,rfl⟩ := mem_image.mp (show w ∈ triples S Δ c from hw)
    change ‖z (pick S Δ c r.w)‖ ≤ _
    rw [onPoint d hr]
    exact pay r (mem_filter.mp hr).1

theorem sliced (d : Prepared Δ α S P J L F C) (z : Term → ℂ) (c : Key) (i : Target) :
    coeff (slice S Δ α z c) i = ∑ a ∈ group S Δ c, if index α a = i then z a else 0 := by
  rw [coeff,sum_filter]
  change ∑ w ∈ (group S Δ c).image Term.w,
    (if index α (pick S Δ c w) = i then z (pick S Δ c w) else 0) = _
  rw [sum_image (inj d c)]
  apply sum_congr rfl
  intro a ha
  rw [onPoint d ha]

def gathered (S : Finset Term) (α : ℤ) (z : Term → ℂ) (i : Target) :=
  ∑ a ∈ S with index α a = i, z a

theorem equal (d : Prepared Δ α S P J L F C) (g : Paid Δ α S P J τ)
    (z : Term → ℂ) (i : Target) :
    (∑ c ∈ P ×ˢ freq F ×ˢ range (τ^6), coeff (slice S Δ α z c) i) =
    gathered S α z i := by
  simp only [sliced d,group]
  rw [sum_fiberwise_of_maps_to (fun _ h => inBlock d g h),gathered,sum_filter]

theorem overlap (d : Prepared Δ α S P J L F C) {i : Target} {c : Key}
    (ne : coeff (slice S Δ α z c) i ≠ 0) :
    c.1.1 ∣ modulus i ∧ c.1.2 ∣ modulus i ∧ c.2.1.natAbs ∣ output i := by
  rw [sliced d] at ne
  obtain ⟨r,hr,val⟩ := exists_ne_zero_of_sum_ne_zero ne
  have e : index α r = i := by by_contra h; simp [h] at val
  obtain ⟨sm,q⟩ := mem_filter.mp hr
  rw [← q,← e]
  exact forget (d.raw r sm)

theorem norm (d : Prepared Δ α S P J L F C) (g : Paid Δ α S P J τ)
    (pay : ∀ a ∈ S, ‖z a‖ ≤ H)
    (apos : 0 < A) (gpos : 1 ≤ G) (kpos : 0 < K)
    (bp : ∀ p ∈ P, Block A G K p) (fp : 0 ≤ F)
    (jp : 1 ≤ J) (lp : 0 < L) (cp : 0 < C) (length : J*L ≤ A) :
    (∑ i ∈ S.image (index α), ‖gathered S α z i‖^2) ≤
      16*K^3*(1+2*(C:ℝ)^2*K)*C*H^2*(τ:ℝ)^16*F*A^2*J^2*(1+Real.log J) := by
  have bound := reducedNorm (τ := (τ:ℝ)) (B := H) (S.image (index α)) (range (τ^6))
    (slice S Δ α z) modulus output apos gpos kpos bp fp jp lp cp length (by positivity)
    (fun p hp r hr => by exact_mod_cast g.differences p hp r hr) (fun c _ => valid d pay c)
    (by
      intro i hi
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
      have b := d.raw a ha
      exact ⟨(nz b).2.2.2,b.positive,Nat.cast_le.mpr (g.targets a ha).1,
        Nat.cast_le.mpr (g.targets a ha).2⟩)
    (fun _ _ _ _ h => overlap d h)
  simp only [equal d g,card_range,Nat.cast_pow] at bound
  apply le_trans bound
  exact le_of_eq (by ring)

def allowance (x : ℝ) := ⌊x^(1/10^55:ℝ)⌋₊

theorem absFreq {m : ℤ} (h : 0 ≤ J) (hm : m ∈ freq J) :
    (m.natAbs:ℝ) ≤ J := by
  rw [← Nat.le_floor_iff h]
  have a := mem_Icc.mp (mem_erase.mp hm).2
  omega

theorem distance {p : Products} {r : ℤ × ℤ} (bp : Block A G K p)
    (jp : 1 ≤ J) (hr : r ∈ freq J ×ˢ freq J) :
    ((residual (a₀ p) (b₀ p) r).natAbs:ℝ) ≤ 2*(K*A)*J := by
  have hr₁ := absFreq (zero_le_one.trans jp) (mem_product.mp hr).1
  have hr₂ := absFreq (zero_le_one.trans jp) (mem_product.mp hr).2
  have ax : (a₀ p:ℝ) ≤ K*A := (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans bp.2.1
  have bx : (b₀ p:ℝ) ≤ K*A := (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans bp.2.2.2.1
  have h := Int.natAbs_sub_le ((b₀ p:ℤ)*r.1) ((a₀ p:ℤ)*r.2)
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast] at h
  apply le_trans (Nat.cast_le.mpr h)
  push_cast
  have kp : 0 ≤ K*A := (Nat.cast_nonneg _).trans ax
  linarith only [mul_le_mul bx hr₁ (Nat.cast_nonneg _) kp,
    mul_le_mul ax hr₂ (Nat.cast_nonneg _) kp]

theorem sizes (h : Actual Δ α a) :
    a.w.d ≤ (residual (a₀ a.p) (b₀ a.p) (pair a.w)).natAbs ∧
    (det a.p a.w).natAbs ≤ (residual (a₀ a.p) (b₀ a.p) (pair a.w)).natAbs ∧
    modulus (index α a) ≤ box Δ a.p := by
  have eq : residual (a₀ a.p) (b₀ a.p) (pair a.w) = det a.p a.w * a.w.d := h.equation
  rw [eq,Int.natAbs_mul,Int.natAbs_natCast]
  have pos := mul_pos (Int.natAbs_pos.mpr (nz h).1) h.nonzero.2.2.1
  exact ⟨Nat.le_of_dvd pos (dvd_mul_left ..),Nat.le_of_dvd pos (dvd_mul_right ..),
    Nat.le_of_dvd (nz h).2.2.1 ⟨_,h.reduced.symm⟩⟩

theorem scale {k : ℕ} {x : ℝ} (param : 10^60 ≤ k) (loc : (2:ℝ)^(2^(3*k^2):ℕ) ≤ x)
    (d : Prepared Δ α S P J L F C) (bp : ∀ p ∈ P, Block A G K p) (jp : 1 ≤ J) (fp : 0 ≤ F)
    (base : K*A ≤ x^(10*k)) (inside : (Δ:ℝ)*(K*A)^2 ≤ x^(10*k))
    (diff : 2*(K*A)*J ≤ x^(10*k))
    (freqCap : α.natAbs*F*(2*(K*A)*J) ≤ x^(10*k)) : Paid Δ α S P J (allowance x) := by
  have div (n : ℕ) (sz : (n:ℝ) ≤ x^(10*k)) : n.divisors.card ≤ allowance x := by
    apply Nat.le_floor
    simpa only [Real.one_rpow,mul_one] using Divisors.fourier (n := n) param loc
      (le_refl (1:ℝ)) (by simpa only [one_pow,mul_one] using sz)
  have boxBound (a : Term) (ha : a ∈ S) : (box Δ a.p:ℝ) ≤ x^(10*k) := by
    have b := bp _ (d.membership a ha).1
    have h := b.2.1
    have g := b.2.2.2.1
    unfold box
    push_cast
    rw [mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left
      (show (a.p.1:ℝ)*a.p.2 ≤ (K*A)^2 by
        rw [sq];exact mul_le_mul h g (by positivity) ((Nat.cast_nonneg _).trans h))
      (by positivity)) inside
  have den (a : Term) (ha : a ∈ S) :
      ((residual (a₀ a.p) (b₀ a.p) (pair a.w)).natAbs:ℝ) ≤ 2*(K*A)*J :=
    distance (bp _ (d.membership a ha).1) jp (d.frequencies a ha)
  constructor
  · intro a ha
    have b := bp _ (d.membership a ha).1
    obtain ⟨l,r,_⟩ := sizes (d.raw a ha)
    have e := (den a ha).trans diff
    exact ⟨div _ (b.2.1.trans base),div _ (b.2.2.2.1.trans base),
      div _ ((Nat.cast_le.mpr l).trans e),div _ ((Nat.cast_le.mpr r).trans e),div _ (boxBound _ ha)⟩
  · intro a ha
    obtain ⟨_,r,h⟩ := sizes (d.raw a ha)
    have v := absFreq fp (d.membership a ha).2
    have u := (Nat.cast_le.mpr r).trans (den a ha)
    refine ⟨div _ ((Nat.cast_le.mpr h).trans (boxBound _ ha)),div _ ?_⟩
    simp only [index,output,Int.natAbs_mul,Nat.cast_mul]
    exact le_trans (mul_le_mul (mul_le_mul_of_nonneg_left v (by positivity)) u
      (by positivity) (by positivity)) freqCap
  · intro p h r hr
    exact div _ ((distance (bp p h) jp hr).trans diff)

end Gap287.G41.Norm
end G41Norm

noncomputable section G41DetectEnergy

/-! The energy passed to the classical spectral estimate is the
squared norm of the original grouped coefficients. Both level
factors and the sign of the output are kept. -/
namespace Gap287.G41.Detector
open Erdos287 Finset Gap287.Signed Spacing Gap287.G41.Norm
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

attribute [local instance high] Gap287.G41.Norm.decTarget

abbrev Key := ℕ+ × ℕ+ × ℤ

def target (i : Key) : Target := (i.1.val,i.2.1.val,i.2.2)

def slot (T U V : ℝ) (b : Bool) :=
  posWin U ×ˢ posWin V ×ˢ (win T).image (signed b)

def cells (T U V : ℝ) (b : Bool) := (slot T U V b).image target

theorem target_inj : Function.Injective target := by
  rintro ⟨u,v,k⟩ ⟨u',v',k'⟩ h
  simp only [target,Prod.mk.injEq] at h
  obtain ⟨hu,hv,rfl⟩ := h
  exact Prod.ext (Subtype.ext hu) (Prod.ext (Subtype.ext hv) rfl)

def table (S : Finset Term) (α : ℤ) (z : Term → ℂ) : Table :=
  fun u v w => gathered S α z (u,v,w)

variable (S : Finset Term) (α : ℤ) (z : Term → ℂ) (T U V : ℝ) (b : Bool)

theorem energy_cells : energy T U V b (table S α z) =
    ∑ i ∈ cells T U V b, ‖gathered S α z i‖^2 := by
  rw [cells,sum_image target_inj.injOn]
  simp only [slot,sum_product,target,energy,table]

theorem off_grid {i : Target} (h : i ∉ S.image (index α)) :
    gathered S α z i = 0 := by
  unfold gathered
  apply sum_eq_zero
  intro a ha
  exact (h (mem_image.mpr ⟨a,mem_filter.mp ha⟩)).elim

theorem energy_grid :
    energy T U V b (table S α z) ≤ ∑ i ∈ S.image (index α), ‖gathered S α z i‖^2 := by
  rw [energy_cells]
  let R := cells T U V b ∩ S.image (index α)
  have h : ∑ i ∈ R, ‖gathered S α z i‖^2 = ∑ i ∈ cells T U V b, ‖gathered S α z i‖^2 := by
    apply sum_subset (inter_subset_left ..)
    intro i hi x
    have n : i ∉ S.image (index α) := fun h => x (mem_inter.mpr ⟨hi,h⟩)
    rw [off_grid S α z n,norm_zero]
    norm_num
  rw [← h]
  exact sum_le_sum_of_subset_of_nonneg (inter_subset_right ..) fun _ _ _ => sq_nonneg _

variable {Δ τ C : ℕ} {P : Finset Products} {J L F H A G K : ℝ}

theorem bound_energy (d : Prepared Δ α S P J L F C) (g : Paid Δ α S P J τ)
    (pay : ∀ a ∈ S, ‖z a‖ ≤ H)
    (apos : 0 < A) (gpos : 1 ≤ G) (kpos : 0 < K)
    (bp : ∀ p ∈ P, Spacing.Block A G K p) (fp : 0 ≤ F)
    (jp : 1 ≤ J) (lp : 0 < L) (cp : 0 < C) (length : J*L ≤ A) :
    energy T U V b (table S α z) ≤
      16*K^3*(1+2*(C:ℝ)^2*K)*C*H^2*(τ:ℝ)^16*F*A^2*J^2*(1+Real.log J) :=
  (energy_grid S α z T U V b).trans (Norm.norm d g pay apos gpos kpos bp fp jp lp cp length)

end Gap287.G41.Detector
end G41DetectEnergy
