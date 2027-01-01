import G41Bridge
import G41Column
import G41Divisors

/-! On the second geometric trace use one unit and two independent
rotations. Keep all four signed Poisson frequencies before taking norms. -/
noncomputable section
namespace Gap287.G41.Lattice
open Finset Trace TraceSum
open scoped Classical
set_option maxHeartbeats 3000000

structure Raw where
  x : ℕ
  y : ℕ
  z : ℕ
  w : ℕ
  i : ℕ
  j : ℕ
  l₁ : ℤ
  l₂ : ℤ
  l₃ : ℤ
  l₄ : ℤ
  deriving DecidableEq

def lift (m x y b : ℕ) (a : ℤ) (z i : ℕ) (u : ℤ) :=
  a*z + (i:ℤ)*(x*b:ℕ)*y - ((x*b:ℕ):ℤ)*m*u

def code (p : Box) (r : Raw) : Entry :=
  ⟨r.x,r.y,r.z,r.w,r.i,r.j,
   lift p.m r.x r.y p.b p.r r.z r.i r.l₁,
   lift p.m r.y r.x p.b p.r r.z r.i r.l₂,
   lift p.n r.x r.y p.b p.s r.w r.j r.l₃,
   lift p.n r.y r.x p.b p.s r.w r.j r.l₄⟩

variable {p : Box} {r : Raw}
variable {x y m b q D z i : ℕ} {a u v : ℤ}

theorem lifts (m x y b : ℕ) (a : ℤ) (z i : ℕ) (u v : ℤ) :
    Side m x y b a z i (lift m x y b a z i u) (lift m y x b a z i v) := by
  unfold Side lift
  constructor
  · exact Int.modEq_iff_dvd.mpr ⟨u,by ring⟩
  · exact Int.modEq_iff_dvd.mpr ⟨v,by push_cast;ring⟩

/-- The representative divided by the full rotation denominator is
the signed residual frequency, with the integral translate retained. -/
theorem frequency (xp : 0 < x) (yp : 0 < y) (bp : 0 < b) (qp : 0 < q) (dp : 0 < D)
    (a : ℤ) (z i : ℕ) (u : ℤ) :
    (lift (q*D) x y b (q*a) z i u : ℚ) / ((x*b:ℕ)*(q*D:ℕ):ℤ) =
      y * Bridge.phase x y b q D z i a - u := by
  unfold lift Bridge.phase
  push_cast
  field_simp

theorem phases (xp : 0 < x) (yp : 0 < y) (bp : 0 < b) (qp : 0 < q) (dp : 0 < D)
    (a : ℤ) (z i : ℕ) (u v : ℤ) :
    Bridge.Represents x y b q D z i a (lift (q*D) x y b (q*a) z i u)
      (lift (q*D) y x b (q*a) z i v) :=
  (Bridge.residuePair xp yp bp qp dp).mpr (lifts ..)

theorem uniqueLift (xp : 0 < x) (bp : 0 < b) (mp : 0 < m)
    (e : lift m x y b a z i u = lift m x y b a z i v) : u = v := by
  exact mul_left_cancel₀ (by positivity : ((x*b:ℕ):ℤ)*m ≠ 0) (sub_right_injective e)

def positive (r : Raw) := 0 < r.x ∧ 0 < r.y

theorem injective (p : Box) : Set.InjOn (code p) {r | positive r} := by
  rintro ⟨x,y,z,w,i,j,k,l,m,n⟩ ⟨xp,yp⟩ ⟨x',y',z',w',i',j',k',l',m',n'⟩ _ e
  simp only [code,Entry.mk.injEq] at e
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,a,b,c,d⟩ := e
  have h₁ := uniqueLift xp p.bp p.mp a
  have h₂ := uniqueLift yp p.bp p.mp b
  have h₃ := uniqueLift xp p.bp p.np c
  have h₄ := uniqueLift yp p.bp p.np d
  simp only [h₁,h₂,h₃,h₄]

structure Legal (p : Box) (r : Raw) : Prop where
  x : 0 < r.x ∧ r.x ≤ p.A
  y : 0 < r.y ∧ r.y ≤ p.A
  z : r.z < level r.x r.y p.b
  w : r.w < level r.x r.y p.b
  inv : r.z*r.w ≡ 1 [MOD level r.x r.y p.b]
  i : r.i < p.m
  j : r.j < p.n
  left : p.m.Coprime r.x ∧ p.m.Coprime r.y
  right : p.n.Coprime r.y
  small : max p.r.natAbs p.s.natAbs < min r.x r.y * p.b

def Within (p : Box) (e : Entry) :=
  (e.r₁.natAbs ≤ p.H ∧ e.s₁.natAbs ≤ p.H) ∧
  (e.r₂.natAbs ≤ p.H ∧ e.s₂.natAbs ≤ p.H) ∧
  (e.r₂-e.r₁).natAbs ≤ p.K ∧ (e.s₂-e.s₁).natAbs ≤ p.K

theorem represent (h : Legal p r) (e : Within p (code p r)) : Fits p (code p r) := by
  have l := h.small.trans_le (Nat.mul_le_mul_right p.b (min_le_left ..))
  have u := h.small.trans_le (Nat.mul_le_mul_right p.b (min_le_right ..))
  exact ⟨h.x.1,h.y.1,h.x.2,h.y.2,h.z,h.w,h.inv,h.i,h.j,h.left.1,h.left.2,h.right,
    max_lt_iff.mp l,max_lt_iff.mp u,lifts ..,lifts ..,e.1,e.2.1,e.2.2⟩

open Column
variable {s : Sizes} {L x₀ : ℝ} {j k : ℕ}

def height (s : Sizes) (L : ℝ) (j : ℕ) :=
  ⌊s.Z * radius L j * s.A / s.J⌋₊

theorem grow (s : Sizes) (hl : 1 ≤ L) (j : ℕ) :
    1 ≤ radius L j ∧ 1 ≤ s.Z * radius L j ∧ 1 ≤ height s L j ∧
    (height s L j:ℝ) * s.J ≤ s.Z * radius L j * s.A := by
  have r : 1 ≤ radius L j := one_le_mul_of_one_le_of_one_le hl (one_le_pow₀ (by norm_num))
  have v := one_le_mul_of_one_le_of_one_le s.zp r
  have a : (s.J:ℝ) ≤ s.A := by
    exact_mod_cast (le_trans (show s.J ≤ s.F*s.J by simpa using Nat.mul_le_mul_right s.J s.fp)
      s.mixed)
  have jp : (0:ℝ) < s.J := by exact_mod_cast s.jp
  have b : 1 ≤ s.Z * radius L j * s.A / s.J := (one_le_div jp).mpr
    (a.trans (le_mul_of_one_le_left (by positivity) v))
  exact ⟨r,v,Nat.le_floor (by simpa), (le_div_iff₀ jp).mp
    (Nat.floor_le (zero_le_one.trans b))⟩

def τ₀ (x L : ℝ) := ⌊x^(1/10^55:ℝ)*L^(1/32:ℝ)⌋₊

structure Scale (s : Sizes) (k : ℕ) (x : ℝ) : Prop where
  param : 10^60 ≤ k
  loc : (2:ℝ)^(2^(3*k^2) : ℕ) ≤ x
  paid : x^(1/10^55:ℝ) ≤ s.T
  base : 2*(s.B:ℝ) ≤ x^(10*k)
  product :
    ((2*s.Δ*s.B:ℝ)*(8*s.Δ*s.Q*s.D^2)*s.Z*s.A*s.R)^2 + (4*(s.Δ:ℝ)*s.Q*s.α*s.F)^2 ≤ x^(10*k)

theorem τcap (g : Scale s k x₀) (hl : 1 ≤ L) :
    1 ≤ τ₀ x₀ L ∧ (τ₀ x₀ L:ℝ) ≤ s.T * L^(1/32:ℝ) := by
  have a : 1 ≤ x₀ := (one_le_pow₀ (by norm_num)).trans g.loc
  have b := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow a (by norm_num : (0:ℝ) ≤ 1/10^55))
    (Real.one_le_rpow hl (by norm_num : (0:ℝ) ≤ 1/32))
  exact ⟨Nat.le_floor (by simpa using b), (Nat.floor_le (zero_le_one.trans b)).trans
    (mul_le_mul_of_nonneg_right g.paid (by positivity))⟩

theorem baseDiv (g : Scale s k x₀) (hl : 1 ≤ L) {b : ℕ} (hb : b ≤ 2*s.B) :
    b.divisors.card ≤ τ₀ x₀ L := by
  apply Nat.le_floor
  apply Divisors.fourier g.param g.loc hl
  have c : (b:ℝ) ≤ 2*s.B := by exact_mod_cast hb
  exact c.trans (g.base.trans (le_mul_of_one_le_right
    ((Nat.cast_nonneg b).trans (c.trans g.base)) (one_le_pow₀ hl)))

theorem envelope (g : Scale s k x₀) (hl : 1 ≤ L)
    (bp : p.b ≤ 2*s.Δ*s.B) (rot : max p.m p.n ≤ 8*s.Δ*s.Q*s.D^2)
    (freq : p.H ≤ p.b * max p.m p.n * height s L j * s.R)
    (num : max p.r.natAbs p.s.natAbs ≤ 4*s.Δ*s.Q*s.α*s.F) :
    Budget p (τ₀ x₀ (radius L j)) := by
  obtain ⟨l,_,_,h⟩ := grow s hl j
  have xp : (height s L j:ℝ) ≤ s.Z * radius L j * s.A :=
    (le_mul_of_one_le_right (by positivity) (show (1:ℝ) ≤ s.J by exact_mod_cast s.jp)).trans h
  have cap : (p.H:ℝ) ≤ (2*s.Δ*s.B:ℝ)*(8*s.Δ*s.Q*s.D^2)*s.Z*s.A*s.R * radius L j := by
    have b : (p.b:ℝ) ≤ 2*s.Δ*s.B := by exact_mod_cast bp
    have r₀ : ((max p.m p.n:ℕ):ℝ) ≤ 8*s.Δ*s.Q*s.D^2 := by exact_mod_cast rot
    calc
      _ ≤ (p.b:ℝ) * ((max p.m p.n:ℕ):ℝ) * height s L j * s.R := by exact_mod_cast freq
      _ ≤ (2*s.Δ*s.B:ℝ) * (8*s.Δ*s.Q*s.D^2) * (s.Z * radius L j * s.A) * s.R := by gcongr
      _ = _ := by ring
  have t : ((goal p).natAbs:ℝ) ≤ (4*(s.Δ:ℝ)*s.Q*s.α*s.F)^2 := by
    rw [goal,Int.natAbs_mul]
    have hh := max_le_iff.mp num
    exact_mod_cast (show p.r.natAbs * p.s.natAbs ≤ (4*s.Δ*s.Q*s.α*s.F)^2 by
      rw [sq];exact Nat.mul_le_mul hh.1 hh.2)
  intro d _ b
  apply Nat.le_floor
  apply Divisors.fourier g.param g.loc l
  have a : (d.natAbs:ℝ) ≤ (p.H:ℝ)^2 + (goal p).natAbs := by rw [sq];exact_mod_cast b
  have b₁ := pow_le_pow_left₀ (Nat.cast_nonneg _) cap 2
  have b₂ := le_mul_of_one_le_right (sq_nonneg (4*(s.Δ:ℝ)*s.Q*s.α*s.F)) (one_le_pow₀ (n := 2) l)
  linarith only [a,b₁,b₂,t,mul_le_mul_of_nonneg_right g.product (sq_nonneg (radius L j))]

/-- The parameters shared over the two rotations in one outer block.
Both signs may be fixed independently before absolute summation. -/
structure Outer (s : Sizes) (L : ℝ) (j : ℕ) where
  set : Finset Index
  qs : Index → Finset ℕ
  boxes : Index → ℕ → Box
  upper : ∀ i ∈ set, admissible s.B s.Q s.D s.F i
  inner : ∀ i ∈ set, ∀ q ∈ qs i, q ∈ interval s.Q
  fixed : ∀ i ∈ set, ∀ q ∈ qs i, let p := boxes i q
    p.A = 2*s.A ∧ p.b = s.Δ*i.b ∧ p.m = s.Δ*q*i.d₁*i.d₂ ∧
    p.n = s.Δ*i.q'*i.d₃*i.d₄ ∧ p.r.natAbs = s.Δ*q*(s.α*i.t) ∧
    p.s.natAbs = s.Δ*i.q'*(s.α*i.t') ∧
    p.H = p.b*max p.m p.n*height s L j*s.R ∧
    p.K = height s L j*(p.b*min p.m p.n)

theorem controls (g : Scale s k x₀) (hl : 1 ≤ L) (a : Outer s L j)
    {i : Index} (hi : i ∈ a.set) {q : ℕ} (hq : q ∈ a.qs i) :
    Budget (a.boxes i q) (τ₀ x₀ (radius L j)) := by
  obtain ⟨_,hb,hm,hn,hr,hs,hh,_⟩ := a.fixed i hi q hq
  have ai := a.upper i hi
  have aq := a.inner i hi q hq
  simp only [admissible,interval,mem_Icc] at ai aq
  obtain ⟨⟨_,b⟩,⟨_,q'⟩,⟨_,u⟩,⟨_,v⟩,⟨_,y⟩,⟨_,z⟩,⟨_,t⟩,⟨_,t'⟩⟩ := ai
  have r := aq.2
  refine envelope g hl ?_ ?_ hh.le ?_
  · rw [hb,mul_comm 2 s.Δ,mul_assoc];gcongr
  · rw [hm,hn,show 8*s.Δ*s.Q*s.D^2 = s.Δ*(2*s.Q)*(2*s.D)*(2*s.D) by ring]
    apply max_le <;> gcongr
  · rw [hr,hs,show 4*s.Δ*s.Q*s.α*s.F = s.Δ*(2*s.Q)*(s.α*(2*s.F)) by ring]
    apply max_le <;> gcongr

structure Band (s : Sizes) (L : ℝ) (j : ℕ) extends Outer s L j where
  points : Index → ℕ → Finset Raw
  value : Index → ℕ → Raw → ℂ
  support : ∀ i ∈ set, ∀ q ∈ qs i, ∀ r ∈ points i q,
    Legal (boxes i q) r ∧ Within (boxes i q) (code (boxes i q) r) ∧
      s.A^2*(r.x.gcd r.y) ≤ r.x*r.y*s.G
  decay : ∀ i ∈ set, ∀ q ∈ qs i, ∀ r ∈ points i q,
    ‖value i q r‖ ≤ s.V / (2^j:ℝ)^8 * ((s.J:ℝ)^4 / (s.R:ℝ)^2)

section
variable (d : Band s L j)

def Band.block : Blocks where
  qset := d.qs
  box := d.boxes
  reps := fun i q => (d.points i q).image (code (d.boxes i q))

def Band.weight (i : Index) (q : ℕ) (e : Entry) :=
  ∑ r ∈ d.points i q, if code (d.boxes i q) r = e then d.value i q r else 0

theorem Band.inj {i : Index} (hi : i ∈ d.set) {q : ℕ} (hq : q ∈ d.qs i) :
    Set.InjOn (code (d.boxes i q)) (d.points i q) := by
  apply (injective _).mono
  intro r hr
  have a := (d.support i hi q hq r hr).1
  exact ⟨a.x.1,a.y.1⟩

theorem Band.same {i : Index} (hi : i ∈ d.set) {q : ℕ} (hq : q ∈ d.qs i)
    {r : Raw} (hr : r ∈ d.points i q) :
    d.weight i q (code (d.boxes i q) r) = d.value i q r := by
  unfold Band.weight
  rw [sum_eq_single_of_mem r hr,if_pos rfl]
  intro t ht h
  exact if_neg (fun e => h (d.inj hi hq ht hr e))

theorem Band.good (g : Scale s k x₀) (hl : 1 ≤ L) :
    Good d.set d.block s.B s.Q s.D s.F s.A s.G (height s L j)
      (ceiling s.B s.Q s.D s.Δ (height s L j) s.R) (τ₀ x₀ (radius L j)) s.Δ s.α := by
  refine ⟨d.upper,d.inner,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    exact baseDiv g (grow s hl j).1 (mem_Icc.mp (d.upper i hi).1).2
  · exact fun i hi q hq => (d.fixed i hi q hq).2.1
  · exact fun i hi q hq => (d.fixed i hi q hq).2.2.1
  · exact fun i hi q hq => (d.fixed i hi q hq).2.2.2.1
  · exact fun i hi q hq => (d.fixed i hi q hq).2.2.2.2.1
  · exact fun _ hi _ hq => controls g hl d.toOuter hi hq
  · exact fun i hi q hq => (d.fixed i hi q hq).1.le
  · intro i hi q hq
    obtain ⟨_,b,m,n,_,_,h,t⟩ := d.fixed i hi q hq
    change (d.boxes i q).K ≤ _ ∧ (d.boxes i q).K ≤ _ ∧ _
    rw [t]
    exact ⟨Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (min_le_left ..)),
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (min_le_right ..)),
      caps (d.upper i hi) (d.inner i hi q hq) b m n h.le⟩
  · intro i hi q hq e he
    obtain ⟨r,hr,rfl⟩ := mem_image.mp he
    have a := d.support i hi q hq r hr
    exact represent a.1 a.2.1
  · intro i hi q hq e he
    obtain ⟨r,hr,rfl⟩ := mem_image.mp he
    exact (d.support i hi q hq r hr).2.2

def Band.shell (g : Scale s k x₀) (hl : 1 ≤ L) : Shell s L j where
  X := height s L j
  τ := τ₀ x₀ (radius L j)
  set := d.set
  boxes := d.block
  w := d.weight
  xp := (grow s hl j).2.2.1
  tp := (τcap g (grow s hl j).1).1
  div := (τcap g (grow s hl j).1).2
  low := (grow s hl j).2.1
  width := (grow s hl j).2.2.2
  good := d.good g hl
  wt := by
    intro i hi q hq e he
    obtain ⟨r,hr,rfl⟩ := mem_image.mp he
    rw [d.same hi hq hr]
    exact d.decay i hi q hq r hr

def Band.sum : ℂ := ∑ i ∈ d.set, ∑ q ∈ d.qs i, ∑ r ∈ d.points i q,
    d.value i q r / (den (d.boxes i q) (code (d.boxes i q) r):ℂ)

theorem Band.equality : d.sum = trace d.block d.set d.weight := by
  unfold Band.sum trace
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

theorem summed (g : Scale s k x₀) (hl : 1 ≤ L) (d : ∀ j, Band s L j) :
    Summable (fun j => (d j).sum) ∧
    ∑' j, ‖(d j).sum‖ ≤ 8/7*Column.price s*L^(33/8 : ℝ) ∧
    ‖∑' j, (d j).sum‖ ≤ 8/7*Column.price s*L^(33/8 : ℝ) := by
  apply Fourier.series hl (pricePos s)
  intro j
  rw [(d j).equality]
  exact Column.one ((d j).shell g hl) hl

#print axioms lifts
#print axioms frequency
#print axioms phases
#print axioms uniqueLift
#print axioms injective
#print axioms represent
#print axioms grow
#print axioms τcap
#print axioms baseDiv
#print axioms envelope
#print axioms controls
#print axioms Band.inj
#print axioms Band.same
#print axioms Band.good
#print axioms Band.equality
#print axioms summed
end Gap287.G41.Lattice
