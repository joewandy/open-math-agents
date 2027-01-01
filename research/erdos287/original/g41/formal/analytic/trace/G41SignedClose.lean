import G41SignedGeometry
import G41FourierMask

noncomputable section G41DetectRank

/-! Split a single grouped sum by two small divisor ordinals.
The two levels determine both products within a part. No choice
of factors is removed from the actual sum. -/
namespace Gap287.G41.Detector.Chart
open Gap287.Signed Invoice Real Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4100000

variable {Δ : ℕ} {α : ℤ} (L : Chart Δ α)

def restrict (P : Finset L.ι) : Chart Δ α := ⟨L.ι,P,L.row⟩

def rowFee (D C : ℝ) (i : L.ι) :=
  ∑ h ∈ (L.row i).f.I, ∑ l ∈ (L.row i).f.K,
    if L.pass ⟨i,h,l⟩ then L.termFee D C ⟨i,h,l⟩ else 0

theorem rows_eq (D C : ℝ) :
    L.allFees D C = ∑ i ∈ L.set, L.rowFee D C i := by
  rw [allFees,all,sum_sigma]
  exact sum_congr rfl fun i _ => sum_product ..

theorem split_price {K : Type} (keys : Finset K) (f : L.ι → K)
    (a : ∀ i ∈ L.set, f i ∈ keys) (D C B : ℝ)
    (b : ∀ k ∈ keys, ‖(L.restrict (L.set.filter fun i => f i = k)).allFees D C‖ ≤ B) :
    ‖L.allFees D C‖ ≤ keys.card*B := by
  rw [rows_eq,← sum_fiberwise_of_maps_to a]
  apply (norm_sum_le _ _).trans
  rw [← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro k hk
  have t := b k hk
  rw [rows_eq] at t
  exact t

def rankPair (i : L.ι) :=
  let a := L.row i
  let T := (a.u*a.v).divisors
  (Norm.rank T a.x,Norm.rank T a.y)

theorem rank_mem (i : L.ι) :
    let a := L.row i
    a.x ∈ (a.u*a.v).divisors ∧ a.y ∈ (a.u*a.v).divisors :=
  let a := L.row i
  let e := (Nat.mul_pos a.up a.vp).ne'
  ⟨Nat.mem_divisors.mpr ⟨a.overlap.1,e⟩,Nat.mem_divisors.mpr ⟨a.overlap.2,e⟩⟩

theorem recover_pair {i r : L.ι} (f : L.rankPair i = L.rankPair r)
    (u : (L.row i).u = (L.row r).u) (v : (L.row i).v = (L.row r).v) :
    (L.row i).x = (L.row r).x ∧ (L.row i).y = (L.row r).y := by
  have h := L.rank_mem i
  simp only [rankPair,u,v,Prod.mk.injEq] at f
  simp only [u,v] at h
  exact ⟨Norm.faithful h.1 (L.rank_mem r).1 f.1,Norm.faithful h.2 (L.rank_mem r).2 f.2⟩

section Rows
variable {s : Column.Sizes} {L : Chart s.Δ α} {k m : ℕ}
    {Z M N κ G X U V D C : ℝ}
    (t : Invoice.Scale k X)

structure Wide (s : Column.Sizes) (α : ℤ) (L : Chart s.Δ α) (Z M N κ : ℝ) : Prop where
  positive : 0 < s.α
  abs : α.natAbs = s.α
  z : 1 ≤ Z
  mp : 0 ≤ M
  np : 0 ≤ N
  kp : 1 ≤ κ
  test : ∀ i ∈ L.set, Rect (L.row i).f s.J Z M N
  ranges : ∀ i ∈ L.set, let a := L.row i
    a.q ∈ TraceSum.interval s.Q ∧ a.t ∈ TraceSum.interval s.F ∧
    a.d₁ ∈ Icc (s.D^2) (4*s.D^2) ∧ a.d₂ ∈ Icc 1 1
  geometry : ∀ i ∈ L.set, let a := L.row i
    a.x ≤ 2*s.A ∧ a.y ≤ 2*s.A ∧
    (s.A:ℝ) ≤ κ * max (a.x:ℝ) a.y ∧
    s.A^2 * a.x.gcd a.y ≤ a.x*a.y*s.G ∧
    (s.Δ*a.q*a.d₁*a.d₂).Coprime a.x ∧ (s.Δ*a.q*a.d₁*a.d₂).Coprime a.y ∧
    s.Δ*a.q*(s.α*a.t) < min a.x a.y * s.Δ

variable (p : Wide s α L Z M N κ)
    (w : Width s α L X) (h : Family s α L G X m)
    (y : Normal s Z M N κ X) {o : Bars (log X)} (a : Alignment s X U V D C G o)

include p w t in
theorem pair_key (i : L.ι) (hi : i ∈ L.set) :
    L.rankPair i ∈ range (Norm.allowance X) ×ˢ range (Norm.allowance X) := by
  have x := t.pos
  obtain ⟨l,r,_⟩ := p.geometry i hi
  have d : (L.row i).x.gcd (L.row i).y ≥ 1 := Nat.gcd_pos_of_pos_left _ (L.row i).xp
  have b := Nat.le_mul_of_pos_left ((L.row i).u*(L.row i).v) d
  rw [(L.row i).eq] at b
  have e : ((2*s.A:ℕ):ℝ) ≤ X^2 := by
    push_cast
    exact (mul_le_mul (t.long (by norm_num)) w.a (by positivity) x.le).trans_eq (by ring)
  have c : (((L.row i).u*(L.row i).v:ℕ).divisors.card) ≤ Norm.allowance X := by
    apply absolute t
    apply (Nat.cast_le.mpr b).trans
    simp only [Nat.cast_mul]
    apply (mul_le_mul (mul_le_mul w.δ ((Nat.cast_le.mpr l).trans e) (by positivity) x.le)
       ((Nat.cast_le.mpr r).trans e) (by positivity) (by positivity)).trans
    exact (le_of_eq (by ring : X*X^2*X^2 = X^5)).trans (pow_le_pow_right₀ t.x (by decide))
  exact mem_product.mpr ⟨mem_range.mpr ((Norm.ordinal (L.rank_mem i).1).trans_le c),
    mem_range.mpr ((Norm.ordinal (L.rank_mem i).2).trans_le c)⟩

include t p w h y a in
theorem wide_price (l : L.Located U V) :
    ‖L.allFees D C‖ ≤ small X^2*(3*goal s o) := by
  have g : 0 ≤ 3*goal s o := by unfold goal;positivity
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (show ((↑((range (Norm.allowance X) ×ˢ range (Norm.allowance X)).card)):ℝ) ≤ small X^2 by
      rw [card_product,card_range,Nat.cast_mul,sq]
      exact mul_le_mul (allowance_cost t) (allowance_cost t) (by positivity) t.sp.le) g)
  apply L.split_price _ L.rankPair (pair_key t p w)
  intro k _
  let P := L.set.filter fun i => L.rankPair i = k
  let T := L.restrict P
  have r (i : T.ι) (hi : i ∈ T.set) : i ∈ L.set := (mem_filter.mp hi).1
  have p' : Params s α T Z M N κ := by
    refine ⟨p.positive,p.abs,p.z,p.mp,p.np,p.kp,?_,fun i hi => p.test _ (r i hi),
      fun i hi => p.ranges _ (r i hi),fun i hi => p.geometry _ (r i hi)⟩
    intro i hi j hj
    exact L.recover_pair ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  have w' : Width s α T X :=
    ⟨w.a,w.d,w.f,w.δ,w.coeff,w.j,w.length,fun i hi => w.lo _ (r i hi),
      fun i hi => w.zero _ (r i hi)⟩
  obtain ⟨z,zz⟩ := h.mult
  have h' : Family s α T G X m :=
    ⟨h.gp,h.sp,fun i hi => h.gc _ (r i hi),⟨z,fun i hi j hj => zz _ (r i hi) _ (r j hj)⟩,
      h.cap,fun i hi => h.left _ (r i hi),fun i hi => h.right _ (r i hi)⟩
  exact all_price p' w' t h' a y (fun i hi => l _ (r i hi))
end Rows

end Gap287.G41.Detector.Chart
end G41DetectRank

noncomputable section G41DetectSpec

/-! Set the integer sizes of a physical rectangle after stripping
the intersections. Only the product of its two auxiliary moduli
is assigned to a common window. -/
namespace Gap287.G41.Detector.Chart
open Gap287.Signed Invoice Real Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

structure Specification (X : ℝ) where
  Δ : ℕ
  α : ℤ
  Q : ℕ
  D : ℕ
  F : ℕ
  A : ℕ
  G : ℕ
  J : ℕ
  U : ℝ
  V : ℝ
  height : ℝ
  width : ℝ
  o : Bars (log X)
  delta : 0 < Δ
  nz : α ≠ 0
  qp : 0 < Q
  dp : 0 < D
  fp : 0 < F
  ap : 0 < A
  gp : 0 < G
  jp : 0 < J
  low : 1 ≤ V
  aux : (Δ:ℝ) ≤ small X
  amp : (α.natAbs:ℝ) ≤ small X
  speed : width ≤ small X*U*height
  base : |log A-(o.a+o.b)| ≤ Bars.margin (log X)
  gcd : o.c+o.d-Bars.margin (log X) ≤ log G
  lengths : o.SizesAt (log Q) (log D) (log F) (log J) (log U) (log V)
    (log width) (log height) (log (256*G:ℕ))
  up : 0 < U
  hp : 0 < height
  wp : 0 < width

namespace Specification
variable {X : ℝ} {k : ℕ} (s : Specification X) (t : Invoice.Scale k X)

theorem one : (1:ℝ) ≤ s.G := by exact_mod_cast s.gp
theorem ar : 0 < (s.A:ℝ) := Nat.cast_pos.mpr s.ap
theorem fr : 0 < (s.F:ℝ) := Nat.cast_pos.mpr s.fp
theorem jr : 0 < (s.J:ℝ) := Nat.cast_pos.mpr s.jp
theorem dr : 0 < (s.D:ℝ) := Nat.cast_pos.mpr s.dp
theorem qr : 0 < (s.Q:ℝ) := Nat.cast_pos.mpr s.qp

theorem active :
    1 < s.U ∧ 1 ≤ s.width ∧ 1 ≤ s.height := by
  obtain ⟨a,_,b,c,_⟩ := s.o.edges s.lengths
  have r := s.o.positive
  rw [← Real.log_lt_log_iff zero_lt_one s.up,← Real.log_le_log_iff zero_lt_one s.wp,
    ← Real.log_le_log_iff zero_lt_one s.hp,Real.log_one]
  exact ⟨by linarith,by linarith,by linarith⟩

include t in
theorem upper :
    s.U ≤ X ∧ s.V ≤ X ∧ s.width ≤ X ∧ s.height ≤ X := by
  obtain ⟨a,e,_⟩ := s.o.edges s.lengths
  have u := s.up
  have v := zero_lt_one.trans_le s.low
  have z := Real.log_nonneg s.low
  have l := s.o.positive
  have x := t.pos
  have g := s.o.high
  have b := s.o.order
  have c := s.o.short
  have f := s.o.rem.1
  have p := (abs_le.mp s.lengths.first).2
  have q := (abs_le.mp s.lengths.second).2
  simp only [Bars.NR,Bars.margin] at p q
  rw [← Real.log_le_log_iff u x,← Real.log_le_log_iff v x,← Real.log_le_log_iff s.wp x,
    ← Real.log_le_log_iff s.hp x]
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

include t in
theorem bounds :
    (s.A:ℝ) ≤ X ∧ (s.Q:ℝ) ≤ X ∧ (s.F:ℝ) ≤ X ∧ (s.D:ℝ) ≤ X ∧ (s.J:ℝ) ≤ X := by
  have a := (abs_le.mp s.base).2
  have l := s.lengths.difference
  have h := s.lengths.aux
  have y := s.lengths.frequency
  have q := s.lengths.qd
  have x := s.o.high
  have s₁ := s.o.sum
  have k₀ := s.o.split
  have l₀ := s.o.low
  obtain ⟨e,b⟩ := s.o.rem
  have h₀ := s.o.positive
  unfold Bars.margin at a l h y q
  rw [← Real.log_le_log_iff s.ar t.pos,← Real.log_le_log_iff s.qr t.pos,
    ← Real.log_le_log_iff s.fr t.pos,← Real.log_le_log_iff s.dr t.pos,
    ← Real.log_le_log_iff s.jr t.pos]
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

include t in
theorem narrow :
    s.F^2 ≤ s.A ∧ s.F*s.J ≤ s.A ∧ 16*s.J*s.D^2 ≤ s.A ∧
    32*s.Q*(s.α.natAbs*s.F) < s.A := by
  have a := (abs_le.mp s.base).1
  obtain ⟨_,_,_,_,_,l,m,j,q⟩ := s.o.edges s.lengths
  have f := s.fr
  have u := s.jr
  have v := s.qr
  have d := s.dr
  have a₀ := s.ar
  have y : 0 < (s.α.natAbs:ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr s.nz)
  have i := Real.log_le_log y s.amp
  have i₁ := Real.log_nonneg (show (1:ℝ) ≤ s.D by exact_mod_cast s.dp)
  rw [t.log_small] at i
  unfold eta at i
  unfold Bars.margin at a
  have a₁ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16)
  have a₂ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 32)
  suffices ((s.F:ℝ)^2 ≤ s.A ∧ (s.F:ℝ)*s.J ≤ s.A ∧ 16*s.J*(s.D:ℝ)^2 ≤ s.A ∧
      32*s.Q*((s.α.natAbs:ℝ)*s.F) < s.A) by exact_mod_cast this
  rw [← Real.log_le_log_iff (by positivity) a₀,← Real.log_le_log_iff (by positivity) a₀,
    ← Real.log_le_log_iff (by positivity) a₀,← Real.log_lt_log_iff (by positivity) a₀]
  simp (disch := positivity) only [Real.log_pow,Real.log_mul]
  push_cast
  have z := t.huge
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

def sizes (s : Specification X) (t : Invoice.Scale k X) : Column.Sizes where
  B := 1
  Q := s.Q
  D := s.D
  F := s.F
  A := s.A
  G := 256*s.G
  J := s.J
  R := 1
  Δ := s.Δ
  α := s.α.natAbs
  C := max 1 ((s.F:ℝ)^2*1*s.Q^2*s.D^4)
  V := small X^30
  Z := small X
  T := small X
  bp := Nat.one_pos
  qp := s.qp
  dp := s.dp
  fp := s.fp
  ap := s.ap
  jp := s.jp
  rp := le_rfl
  δp := s.delta
  vp := by positivity
  cp := le_max_left ..
  zp := t.low
  tp := t.sp.le
  first := (s.narrow t).1
  mixed := (s.narrow t).2.1
  gain := by
    rw [Nat.cast_one]
    apply le_trans (le_max_right 1 _)
    exact le_mul_of_one_le_right (zero_le_one.trans (le_max_left ..))
      (one_le_pow₀ (show (1:ℝ) ≤ s.J by exact_mod_cast s.jp) (n:=2))

theorem alignment (t : Invoice.Scale k X) :
    Alignment (s.sizes t) X s.U s.V s.height s.width s.G s.o := by
  obtain ⟨a,b,c,d⟩ := s.upper t
  exact ⟨s.lengths,s.base,s.gcd,s.one,s.amp,Int.natAbs_pos.mpr s.nz,(s.bounds t).2.1,
    s.active.1,s.low,s.active.2.2,s.active.2.1,a,b,d,c,s.speed⟩

def rate (X : ℝ) := small X^4
def amplitude (X : ℝ) := (small X/2)*26

theorem normal_spec (t : Invoice.Scale k X) :
    Normal (s.sizes t) (rate X) (amplitude X) (amplitude X) 8 X := by
  have z := t.sp
  have y : amplitude X ≤ small X^2 := by
    have a := t.up (show (13:ℝ) ≤ 10^60 by norm_num)
    exact (le_of_eq (by unfold amplitude;ring : amplitude X = 13*small X)).trans
      ((mul_le_mul_of_nonneg_right a z.le).trans_eq (sq _).symm)
  exact ⟨rfl,rfl,rfl,s.amp,s.aux,le_rfl,y,y,t.up (by norm_num)⟩

theorem drift_bound (t : Invoice.Scale k X) {R : ℝ} (a : R ≤ small X^2) :
    2*(Slices.drift 0+R) ≤ rate X := by
  have b := t.up (show (124:ℝ) ≤ 10^60 by norm_num)
  have i := t.up (show (4:ℝ) ≤ 10^60 by norm_num)
  have p := le_self_pow₀ t.low (by decide : 2 ≠ 0)
  have y := mul_le_mul_of_nonneg_right i (sq_nonneg (small X))
  unfold rate Slices.drift
  rw [abs_zero]
  linarith only [y,b,a,p,pow_le_pow_right₀ t.low (by decide : 3 ≤ 4)]

end Specification
open Specification

end Gap287.G41.Detector.Chart
end G41DetectSpec

noncomputable section G41DetectSealed

/-! From finite rectangular rows to the signed estimate. The only
required occurrence count concerns arithmetic labels. The fast
variables are the original transform increments. -/
namespace Gap287.G41.Detector.Chart
open Gap287.Signed Invoice Real Finset Specification Slices
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4600000

variable {X : ℝ} {k m j : ℕ} {s : Specification X}
    {L : Chart s.Δ s.α} {b : Bool} {W R : ℝ} {H : ℤ → ℂ}

structure Aligned (s : Specification X) (j : ℕ) (b : Bool) (H : ℤ → ℂ)
    (a : Line s.Δ s.α) : Prop where
  width : s.J = size j
  left : s.A ≤ 8*a.x ∧ a.x ≤ 2*s.A
  right : s.A ≤ 8*a.y ∧ a.y ≤ 2*s.A
  gcd : s.G ≤ a.x.gcd a.y ∧ a.x.gcd a.y ≤ 4*s.G
  q : a.q ∈ TraceSum.interval s.Q
  t : a.t ∈ TraceSum.interval s.F
  d : a.d₁ ∈ Icc (s.D^2) (4*s.D^2)
  e : a.d₂ = 1
  u : (⟨a.u,a.up⟩:ℕ+) ∈ posWin s.U
  v : (⟨a.v,a.vp⟩:ℕ+) ∈ posWin s.V
  x : (s.Δ*a.q*a.d₁*a.d₂).Coprime a.x
  y : (s.Δ*a.q*a.d₁*a.d₂).Coprime a.y
  shape : ∃ c d : ℂ, a.f = doubleCut j b H H c d ∧
    ‖c‖ ≤ small X/2 ∧ ‖d‖ ≤ small X/2

variable (t : Invoice.Scale k X)
    (a : ∀ i ∈ L.set, Aligned s j b H (L.row i))
    (l : T j ≤ W) (u : 0 ≤ R) (e : R ≤ small X^2) (p : Soft W R H)

include t a l u e p in
theorem wide :
    Wide (s.sizes t) s.α L (rate X) (amplitude X) (amplitude X) 8 := by
  have z := t.sp
  refine ⟨Int.natAbs_pos.mpr s.nz,rfl,one_le_pow₀ t.low,?_,?_,by norm_num,?_,?_,?_⟩
  · unfold amplitude;positivity
  · unfold amplitude;positivity
  · intro i hi
    obtain ⟨c,d,f,m,n⟩ := (a i hi).shape
    change Rect (L.row i).f (s.J:ℝ) _ _ _
    rw [f,(a i hi).width]
    exact double_window l u (drift_bound t e) p p b m n
  · intro i hi
    have q := a i hi
    exact ⟨q.q,q.t,q.d,by rw [q.e];simp⟩
  intro i hi
  let r := L.row i
  have y := a i hi
  obtain ⟨x₀,x⟩ := y.left
  obtain ⟨v₀,v⟩ := y.right
  have g := y.gcd.2
  have z₀ : s.A ≤ 8 * min r.x r.y := by
    rw [mul_min_of_nonneg _ _ (by decide : 0 ≤ (8:ℕ))]
    exact le_min x₀ v₀
  refine ⟨x,v,?_,?_,y.x,y.y,?_⟩
  · change (s.A:ℝ) ≤ 8 * max (r.x:ℝ) r.y
    exact le_trans (by exact_mod_cast x₀ : (s.A:ℝ) ≤ 8*r.x)
      (mul_le_mul_of_nonneg_left (le_max_left ..) (by norm_num))
  · change s.A^2 * r.x.gcd r.y ≤ r.x*r.y*(256*s.G)
    rw [sq]
    exact (Nat.mul_le_mul (Nat.mul_le_mul x₀ v₀) g).trans_eq (by ring)
  change s.Δ*r.q*(s.α.natAbs*r.t) < min r.x r.y * s.Δ
  have f := (mem_Icc.mp y.t).2
  have q := (mem_Icc.mp y.q).2
  have m : 8*(r.q*(s.α.natAbs*r.t)) < 8*min r.x r.y := by
    calc
      _ ≤ 8*((2*s.Q)*(s.α.natAbs*(2*s.F))) := by gcongr
      _ = 32*s.Q*(s.α.natAbs*s.F) := by ring
      _ < s.A := (s.narrow t).2.2.2
      _ ≤ _ := z₀
  rw [mul_assoc,mul_comm (min ..)]
  exact Nat.mul_lt_mul_of_pos_left (Nat.lt_of_mul_lt_mul_left m) s.delta

include t a in
theorem width :
    Width (s.sizes t) s.α L X := by
  obtain ⟨x,_,f,d,y⟩ := s.bounds t
  refine ⟨x,d,f,s.aux.trans t.normal,s.amp.trans t.normal,y,?_,?_,?_⟩
  · change 16*(s.J:ℝ)*s.D^2 ≤ s.A
    exact_mod_cast (s.narrow t).2.2.1
  · exact fun i hi => ⟨(a i hi).left.1,(a i hi).right.1⟩
  intro i hi
  obtain ⟨c,d,f,_⟩ := (a i hi).shape
  rw [f]
  exact ⟨unit_null j b false H c,unit_null j b true H d⟩

include t a l p in
theorem family (h : L.Multiplicity m) (m₀ : (m:ℝ) ≤ small X) :
    Family (s.sizes t) s.α L s.G X m := by
  refine ⟨s.one,?_,?_,h,m₀,?_,?_⟩
  · exact Nat.mul_pos (by decide : 0 < 256) s.gp
  · intro i hi
    change (s.G:ℝ) ≤ ((L.row i).x.gcd (L.row i).y:ℝ) ∧
      ((L.row i).x.gcd (L.row i).y:ℝ) ≤ 4*s.G
    exact_mod_cast (a i hi).gcd
  · intro i hi x _
    obtain ⟨c,d,f,g,_⟩ := (a i hi).shape
    rw [f]
    exact (unit_cost l p b false g x).trans_eq (by ring)
  intro i hi x _
  obtain ⟨c,d,f,_,g⟩ := (a i hi).shape
  rw [f]
  exact (unit_cost l p b true g x).trans_eq (by ring)

def maximumCost (s : Specification X) :=
  small X^2*(3*((s.A:ℝ)*Real.exp (2*s.o.NR-0.00009*Real.log X)/s.Q))

include t a l u e p in
theorem signed_rows (h : L.Multiplicity m) (m₀ : (m:ℝ) ≤ small X) :
    ‖L.allFees s.height s.width‖ ≤ maximumCost s :=
  wide_price t (wide t a l u e p) (width t a) (family t a l p h m₀)
    (normal_spec s t) (alignment s t) (fun i hi => ⟨(a i hi).u,(a i hi).v⟩)

end Gap287.G41.Detector.Chart
end G41DetectSealed
