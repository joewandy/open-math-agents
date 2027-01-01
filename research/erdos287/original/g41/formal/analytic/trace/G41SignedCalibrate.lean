import G41SignedRates

noncomputable section G41DetectTune

/-! Set the two auxiliary integer radii separately. The radius
controlling the derivatives depends on the actual output annulus.
The spectral saving is independent of that annulus. -/
namespace Gap287.G41.Detector.Chart
open Gap287.Signed Invoice Real Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {s : Column.Sizes} {α : ℤ} {L : Chart s.Δ α} {j k m : ℕ}
    {Z M N κ G X U V R D C W : ℝ}

def liftHeight (s : Column.Sizes) : ℝ :=
  max 1 ((s.J:ℝ)^2 / (s.F*s.Q^2*s.D^4))

theorem lift_low (s : Column.Sizes) : 1 ≤ liftHeight s := le_max_left ..

def reach (s : Column.Sizes) (G : ℝ) (j : ℕ) :=
  max 1 (Shift.ratio s.α s.F s.A s.J G s.D (Slices.T j))

theorem reach_low (s : Column.Sizes) (G : ℝ) (j : ℕ) : 1 ≤ reach s G j := le_max_left ..

def tuned (s : Column.Sizes) (G : ℝ) (j : ℕ) : Column.Sizes :=
  {s with
    B := dyad (liftHeight s) 19
    R := ⌈reach s G j⌉₊
    C := max 1 ((s.F:ℝ)^2 * dyad (liftHeight s) 19*s.Q^2*s.D^4)
    bp := Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)) (by positivity)
    rp := Nat.ceil_pos.mpr (zero_lt_one.trans_le (reach_low ..))
    cp := le_max_left ..
    gain := (le_max_right ..).trans (le_mul_of_one_le_right
      (zero_le_one.trans (le_max_left ..)) (one_le_pow₀ (by exact_mod_cast s.jp))) }

theorem radii (s : Column.Sizes) (gp : 1 ≤ G) (j : ℕ) : Radii (tuned s G j) j G := by
  refine ⟨zero_lt_one.trans_le gp,Nat.le_ceil (reach s G j),?_⟩
  change (⌈reach s G j⌉₊:ℝ) ≤ 2*reach s G j
  linarith only [Nat.ceil_lt_add_one (zero_le_one.trans (reach_low s G j)),reach_low s G j]

theorem base_size (s : Column.Sizes) (G : ℝ) (j : ℕ) :
    ((tuned s G j).B:ℝ) ≤ 2^19 * liftHeight s := by
  change ((dyad (liftHeight s) 19:ℕ):ℝ) ≤ _
  have a := lift_low s
  unfold dyad bottom
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_max,Nat.cast_one,Nat.cast_ofNat,mul_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact max_le a ((Nat.floor_le (by linarith : 0 ≤ liftHeight s/4)).trans
    (div_le_self (zero_le_one.trans a) (by norm_num)))

variable (t : Invoice.Scale k X) (w : Width s α L X) (h : Family s α L G X m)

theorem den (s : Column.Sizes) : 1 ≤ (s.F:ℝ)*s.Q^2*s.D^4 :=
  one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by exact_mod_cast s.fp)
      (one_le_pow₀ (by exact_mod_cast s.qp))) (one_le_pow₀ (by exact_mod_cast s.dp))

include w t in
theorem lift_bound : liftHeight s ≤ X^3 := by
  have l := pow_le_pow_right₀ t.x (by decide : 2 ≤ 3)
  apply max_le (one_le_pow₀ t.x)
  exact ((div_le_self (by positivity) (den s)).trans (pow_le_pow_left₀
    (by positivity) w.j 2)).trans l

include t in
theorem saving (s : Column.Sizes) (G : ℝ) (j : ℕ) (r : 1 < liftHeight s) :
    (s.F:ℝ)*(tuned s G j).B*s.Q^2*s.D^4 ≤ small X*s.J^2 := by
  have a : 1 < (s.J:ℝ)^2 / (s.F*s.Q^2*s.D^4) :=
    lt_of_not_ge fun e => r.not_ge (max_le le_rfl e)
  have e : liftHeight s*((s.F:ℝ)*s.Q^2*s.D^4) = s.J^2 := by
    rw [liftHeight,max_eq_right a.le,div_mul_cancel₀ _ (zero_lt_one.trans_le (den s)).ne']
  calc
    _ ≤ (s.F:ℝ)*(2^19*liftHeight s)*s.Q^2*s.D^4 := by gcongr;exact base_size s G j
    _ = 2^19 * (liftHeight s * ((s.F:ℝ)*s.Q^2*s.D^4)) := by ring
    _ ≤ _ := by rw [e]; exact mul_le_mul_of_nonneg_right (t.up (by norm_num)) (by positivity)

include t w h in
theorem radial (j : ℕ) : ((tuned s G j).R:ℝ) ≤ X^5 := by
  have e : reach s G j ≤ X^4 := by
    have y : 1 ≤ G*(s.D:ℝ)^2*Slices.T j :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le h.gp
          (one_le_pow₀ (by exact_mod_cast s.dp))) (Slices.lower j)
    apply max_le (one_le_pow₀ t.x)
    apply (div_le_self (by positivity) y).trans
    have x := t.pos
    have a := w.coeff
    have b := w.f
    have c := w.a
    have d := w.j
    calc
      _ ≤ X*X*X*X := by gcongr
      _ = _ := by ring
  have a := (radii s h.gp j).bounds.2
  change ((tuned s G j).R:ℝ) ≤ 2*reach s G j at a
  exact (a.trans (mul_le_mul (t.long (by norm_num)) e
    (zero_le_one.trans (reach_low ..)) t.pos.le)).trans_eq (by ring)

include t w h in
theorem sufficient (y : Normal s Z M N κ X) (q : (s.Q:ℝ) ≤ X) (j : ℕ) :
    Lattice.Scale (tuned s G j) k X := by
  have x := t.pos
  have z := t.long (show (2:ℝ) ≤ 10^60 by norm_num)
  have b : ((tuned s G j).B:ℝ) ≤ X^4 := by
    apply le_trans (base_size s G j)
    exact (mul_le_mul (t.long (by norm_num)) (lift_bound t w)
      (zero_le_one.trans (lift_low s)) x.le).trans_eq (by ring)
  refine ⟨t.kp,t.start,?_,?_,?_⟩
  · change X^(1/10^55:ℝ) ≤ s.T
    rw [y.t]
    exact Real.rpow_le_rpow_of_exponent_le t.x (by norm_num [eta])
  · exact (mul_le_mul z b (by positivity) x.le).trans
      ((le_of_eq (by ring : X*X^4 = X^5)).trans (charge_range t (by decide)))
  have v := t.long (show (8:ℝ) ≤ 10^60 by norm_num)
  have c := t.long (show (4:ℝ) ≤ 10^60 by norm_num)
  have d := w.d
  have δ := w.δ
  have a := w.a
  have co := w.coeff
  have f := w.f
  have y₁ := radial t w h j
  have y₂ := y.z.le.trans t.normal
  have y₃ := zero_le_one.trans s.zp
  have i : ((2*s.Δ*(tuned s G j).B:ℝ)*(8*s.Δ*s.Q*s.D^2)*s.Z*s.A*(tuned s G j).R)^2 ≤
      X^36 := by
    calc
      _ ≤ ((X*X*X^4)*(X*X*X*X^2)*X*X*X^5)^2 := by gcongr
      _ = _ := by ring
  have p : (4*(s.Δ:ℝ)*s.Q*s.α*s.F)^2 ≤ X^10 := by
    calc
      _ ≤ (X*X*X*X*X)^2 := by gcongr
      _ = _ := by ring
  apply le_trans (add_le_add i p)
  apply le_trans _ (charge_range t (by decide : 37 ≤ 100))
  have l := mul_le_mul_of_nonneg_right z (pow_nonneg x.le 36)
  linarith only [l,pow_le_pow_right₀ t.x (by decide : 10 ≤ 36)]

end Gap287.G41.Detector.Chart
end G41DetectTune

noncomputable section G41DetectCeiling

/-! The size of an active determinant includes the common divisor
and both short moduli in the denominator. -/
namespace Gap287.G41.Detector.Chart
open Gap287.Signed Invoice Real Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

def ceiling (s : Column.Sizes) (G : ℝ) :=
  max 1 (16*s.α*s.F*s.A*(s.J:ℝ)/(G*s.D^2))

variable {s : Column.Sizes} {α : ℤ} {L : Chart s.Δ α} {j k m : ℕ}
    {Z M N κ G X U V R D C W : ℝ}
    (p : Params s α L Z M N κ) (h : Family s α L G X m)

include p h in
theorem end_value (a : L.Address) (u : a ∈ L.all) (v : L.pass a) :
    (L.value a : ℝ) ≤ ceiling s G := by
  obtain ⟨k,e⟩ := mem_sigma.mp u
  obtain ⟨l,r⟩ := mem_product.mp e
  let z := L.row a.1
  have g : G ≤ (z.x.gcd z.y:ℝ) := (h.gc _ k).1
  obtain ⟨x,y,_⟩ := p.geometry _ k
  have x₁ : (z.x:ℝ) ≤ 2*s.A := by exact_mod_cast x
  have x₂ : (z.y:ℝ) ≤ 2*s.A := by exact_mod_cast y
  obtain ⟨_,i,o,o'⟩ := p.ranges _ k
  have f : (z.t:ℝ) ≤ 2*s.F := by exact_mod_cast (mem_Icc.mp i).2
  have d₁ : (s.D:ℝ)^2 ≤ z.d₁ := by exact_mod_cast (mem_Icc.mp o).1
  have d₂ : (1:ℝ) ≤ z.d₂ := by exact_mod_cast (mem_Icc.mp o').1
  have b₁ := (p.test _ k).lo _ l
  have b₂ := (p.test _ k).hi _ r
  have big : |(a.2.1:ℝ)*z.y-(a.2.2:ℝ)*z.x| ≤ 8*s.J*(s.A:ℝ) := by
    apply (abs_sub ..).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ z.y by positivity),
      abs_of_nonneg (show (0:ℝ) ≤ z.x by positivity)]
    calc
      _ ≤ 2*(s.J:ℝ)*(2*s.A)+2*(s.J:ℝ)*(2*s.A) := by gcongr
      _ = _ := by ring
  have eq : (L.value a:ℝ)*(z.x.gcd z.y:ℝ)*(z.d₁*z.d₂) =
      (α:ℝ)*z.t*((a.2.1:ℝ)*z.y-(a.2.2:ℝ)*z.x) := by
    have d := congrArg (fun n : ℤ => (n:ℝ)) ((z.atMod 1).natural a.2.1 a.2.2 v)
    simp only [Block.det,Line.atMod,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,Int.cast_sub] at d
    exact d
  have α₀ : |(α:ℝ)| = s.α := by rw [← Int.cast_abs,← Int.natCast_natAbs,p.abs,Int.cast_natCast]
  have dp : 0 < (s.D:ℝ) := Nat.cast_pos.mpr s.dp
  have gp := zero_lt_one.trans_le h.gp
  apply le_trans _ (le_max_right ..)
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ |(L.value a:ℝ)| * ((z.x.gcd z.y:ℝ)*(z.d₁*z.d₂)) := by
      have lower : (s.D:ℝ)^2 ≤ (z.d₁:ℝ)*z.d₂ := by
        simpa using mul_le_mul d₁ d₂ zero_le_one (by positivity)
      exact mul_le_mul (le_abs_self _) (mul_le_mul g
        lower (by positivity) (by positivity))
          (by positivity) (abs_nonneg _)
    _ = |(L.value a:ℝ)*(z.x.gcd z.y:ℝ)*(z.d₁*z.d₂)| := by
      rw [abs_mul,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ z.x.gcd z.y by positivity),
        abs_of_nonneg (show (0:ℝ) ≤ z.d₁*z.d₂ by positivity),mul_assoc]
    _ = |(α:ℝ)| * (z.t:ℝ)*|(a.2.1:ℝ)*z.y-(a.2.2:ℝ)*z.x| := by
      rw [eq,abs_mul,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ z.t by positivity)]
    _ ≤ (s.α:ℝ)*(2*s.F)*(8*s.J*s.A) := by rw [α₀];gcongr
    _ = _ := by ring

/-- All conditions which still concern the original lengths can be
checked once, at the largest possible positive frequency. -/
structure Envelope (s : Column.Sizes) (X U V D C G : ℝ) : Prop where
  ranges : Ranges eta X U V D C (ceiling s G)
  supply : ceiling s G ≤ U*V
  speed : C ≤ small X*U*D
  height : 100*Real.exp 6 ≤ Gap287.Signed.height U V C (topWindow eta X V C D) (ceiling s G)
  aux : (s.Q:ℝ) ≤ X

variable (w : Width s α L X) (t : Invoice.Scale k X) (y : Normal s Z M N κ X)
    (a : Envelope s X U V D C G)

include w t a in
theorem service (hj : j ∈ Slices.layers (ceiling s G)) :
    Service (tuned s G j) X U V D C (liftHeight s) j := by
  have r := a.ranges
  have e := Slices.scale_le r.t hj
  refine ⟨⟨r.eps,r.eps1,r.cap,r.u,r.v,r.d,r.c,Slices.lower j,r.ux,r.vx,r.dx,r.cx,e.trans r.tx⟩,
    a.height.trans ?_,e.trans a.supply,a.speed,lift_low s,lift_bound t w,fun u =>
      ⟨le_rfl,saving t s G j u⟩⟩
  have u := zero_lt_one.trans r.u
  have v := zero_lt_one.trans_le r.v
  have c := zero_lt_one.trans_le r.c
  have q := Slices.pos j
  have i := zero_lt_one.trans_le (t.frequency r).1
  unfold Gap287.Signed.height
  gcongr

include p h w t y a in
theorem pay_all (b : Bool) (q : L.Located U V) :
    ‖L.aggregate b D C‖ ≤ small X * billAt s X U V D C (liftHeight s) := by
  have r := a.ranges
  have u := zero_lt_one.trans r.u
  have v := zero_lt_one.trans_le r.v
  have d := zero_lt_one.trans_le r.d
  have x := t.sp
  have z : 0 ≤ billAt s X U V D C (liftHeight s) :=
    mul_nonneg (by unfold common;positivity) (Invoice.price_nonneg u.le d.le)
  have bound : 1+3*Real.log (ceiling s G) ≤ small X := by
    have e := Real.log_le_log (zero_lt_one.trans_le r.t) r.tx
    linarith only [e,t.logCost,t.huge]
  apply le_trans _ (mul_le_mul_of_nonneg_right bound z)
  apply L.sum_bound b D C q r.t (end_value p h) z
  intro j hj
  let s' := tuned s G j
  have p' : Params s' α L Z M N κ :=
    ⟨p.positive,p.abs,p.z,p.mp,p.np,p.kp,p.single,p.test,p.ranges,p.geometry⟩
  have w' : Width s' α L X :=
    ⟨w.a,w.d,w.f,w.δ,w.coeff,w.j,w.length,w.lo,w.zero⟩
  have h' : Family s' α L G X m :=
    ⟨h.gp,h.sp,h.gc,h.mult,h.cap,h.left,h.right⟩
  have y' : Normal s' Z M N κ X :=
    ⟨y.v,y.z,y.t,y.α,y.δ,y.speed,y.left,y.right,y.k⟩
  exact charge p' w' t h' y' j b (service w t a hj) (radii s h.gp j)
    (sufficient t w h y a.aux j)

end Gap287.G41.Detector.Chart
end G41DetectCeiling

noncomputable section G41DetectLengths

/-! The logarithmic lengths in the second square are not exact
monomials in the original scale. Record the tolerances before using
the inequalities, and keep both common divisors in the price. -/
namespace Gap287.G41.Detector.Chart
open Gap287.Signed Invoice Real Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5800000

/-- B, X and both pairs of factor lengths are logarithms, in
natural units, before the harmless endpoint changes. -/
structure Bars (v : ℝ) where
  B : ℝ
  X : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  ε : ℝ
  positive : 0 < v
  low : 0.47499999995*v ≤ X
  split : 0.000001*v ≤ B-X
  high : B ≤ 0.57452*v
  order : b ≤ a
  short : 0 ≤ b
  first : 0 ≤ c ∧ c ≤ a
  second : 0 ≤ d ∧ d ≤ b
  inside : 2*B-(a+b) ≤ 0.89982*v
  outside : 2*B+3*(a+b) ≤ 1.89982*v
  sum : a+b ≤ 0.342*v
  rem : 0 ≤ ε ∧ ε ≤ 0.025*v

namespace Bars
variable {v : ℝ} (o : Bars v) {q r f j u w C D g P T y L : ℝ}

def NR := o.B + 0.025*v-o.ε

def margin (v : ℝ) : ℝ := v/10^8

structure SizesAt (o : Bars v) (q r f j u w C D g : ℝ) : Prop where
  qd : q + o.ε ≤ 0.025*v + margin v
  aux : r ≤ o.ε + margin v
  frequency : j ≤ o.B+o.X-0.95*v+margin v
  difference : f ≤ o.B-o.X+margin v
  level₁ : |u-(2*o.a-o.c)| ≤ margin v
  level₂ : |w-(2*o.b-o.d)| ≤ margin v
  first : |C-(o.NR-o.b)| ≤ margin v
  second : |D-(o.NR-o.a)| ≤ margin v
  shared : g ≤ o.c+o.d+margin v

variable (t : SizesAt o q r f j u w C D g)

include t in
theorem edges :
    0.025*v ≤ u ∧ u+w ≤ 0.69*v ∧ 0.1*v ≤ C ∧
    0.1*v ≤ D ∧ 0.025*v ≤ w+C-D ∧
    2*f ≤ o.a+o.b-0.049*v ∧ f+j ≤ o.a+o.b-0.049*v ∧
    j+2*r ≤ o.a+o.b-0.00017*v ∧
    q+r+f ≤ o.a+o.b-0.024*v := by
  obtain ⟨p₁,p₂⟩ := abs_le.mp t.level₁
  obtain ⟨p₃,p₄⟩ := abs_le.mp t.level₂
  obtain ⟨p₅,p₆⟩ := abs_le.mp t.first
  obtain ⟨p₇,p₈⟩ := abs_le.mp t.second
  have a := t.qd
  have b := t.aux
  have c := t.frequency
  have d := t.difference
  have h := o.positive
  have A := o.inside
  have B := o.sum
  have l := o.low
  have x := o.split
  have i := o.order
  have j₀ := o.short
  obtain ⟨z₁,z₂⟩ := o.first
  obtain ⟨z₃,z₄⟩ := o.second
  obtain ⟨z₅,z₆⟩ := o.rem
  simp only [NR,margin] at *
  repeat' apply And.intro
  all_goals linarith

include t in
theorem top_bound (hg : o.c+o.d-margin v ≤ L) (hr : 0 ≤ r)
    (e : y ≤ margin v) (m : T ≤ o.a+o.b+margin v) :
    max 0 (y+f+T+j-(L+2*r)) ≤ u+w ∧
    max 0 (y+f+T+j-(L+2*r)) ≤ v := by
  obtain ⟨_,b,_,_,_,_,k,_⟩ := o.edges t
  obtain ⟨p₁,_⟩ := abs_le.mp t.level₁
  obtain ⟨p₂,_⟩ := abs_le.mp t.level₂
  obtain ⟨_,z₁⟩ := o.first
  obtain ⟨_,z₂⟩ := o.second
  have h := o.positive
  have a := o.inside
  have l := o.low
  have x := o.split
  unfold margin at *
  have z : max 0 (y+f+T+j-(L+2*r)) ≤ u+w := max_le (by linarith) (by linarith)
  exact ⟨z,by linarith⟩

/- P is the logarithm of the enlarged first window. R is the
logarithm of the exceptional column gain. -/
include t in
theorem total {R : ℝ} (p : P ≤ w+C-D+margin v)
    (y : 2*j-f-2*q-4*r ≤ R) :
    q-2*o.NR+g/2+f/2+j+D+u+(w+P)/2+
      max 0 (2*C+w-(2*(u+w)+R))/4+margin v ≤ -0.00009*v := by
  obtain ⟨p₁,p₂⟩ := abs_le.mp t.level₁
  obtain ⟨p₃,p₄⟩ := abs_le.mp t.level₂
  obtain ⟨p₅,p₆⟩ := abs_le.mp t.first
  obtain ⟨p₇,p₈⟩ := abs_le.mp t.second
  have s := t.shared
  have a := t.qd
  have b := t.aux
  have c := t.frequency
  have d := t.difference
  have h := o.positive
  have A := o.outside
  have B := o.high
  have l := o.low
  have x := o.split
  have i := o.first.1
  have k := o.second.1
  have r₀ := o.rem.1
  simp only [NR,margin] at *
  rcases le_total (0:ℝ) (2*C+w-(2*(u+w)+R)) with m|m
  · rw [max_eq_right m]
    linarith
  rw [max_eq_left m]
  linarith

include t in
theorem diagonal {A : ℝ} (a : o.a+o.b-margin v ≤ A) :
    2*q+2*r+f+j-A ≤ -0.00017*v := by
  have h := o.positive
  have i := o.inside
  have b := t.qd
  have c := t.aux
  have d := t.frequency
  have e := t.difference
  unfold margin at *
  linarith

end Bars
open Bars

end Gap287.G41.Detector.Chart
end G41DetectLengths

noncomputable section G41DetectAlign

/-! Verify the physical height even at the largest output. This
argument only uses W ≤ UV and the lower bound on the c-length. -/
namespace Gap287.G41.Detector.Chart
open Gap287.Signed Invoice Real Finset Bars
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

variable {s : Column.Sizes} {k : ℕ} {X U V D C G W : ℝ}
    (t : Invoice.Scale k X)

include t in
theorem large_height (r : Ranges eta X U V D C W)
    (z : 0.1*log X ≤ log C) (l : W ≤ U*V) :
    100*exp 6 ≤ Gap287.Signed.height U V C (topWindow eta X V C D) W := by
  have v := zero_lt_one.trans_le r.v
  have c := zero_lt_one.trans_le r.c
  have u := zero_lt_one.trans r.u
  have w := zero_lt_one.trans_le r.t
  have b := t.sp
  have p₀ : 0 < topWindow eta X V C D := zero_lt_one.trans_le (t.frequency r).1
  have p : topWindow eta X V C D ≤ small X^2*(V*C) := by
    have m := max_le (one_le_mul_of_one_le_of_one_le r.v r.c)
      (div_le_self (show 0 ≤ V*C by positivity) r.d)
    rw [sq]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (t.up (by norm_num)) b.le) m
      (by positivity) (by positivity)
  have low : small X^4 ≤ C := by
    apply (Real.log_le_log_iff (by positivity) c).mp
    rw [Real.log_pow,t.log_small]
    push_cast
    unfold eta
    linarith only [z,t.huge]
  have i : 100*exp 6*(2*π) ≤ small X := by
    have a : 100*exp 6*(2*π) ≤ 800*exp 6 :=
      (mul_le_mul_of_nonneg_left (show 2*π ≤ 8 by linarith only [Real.pi_lt_four])
        (by positivity : 0 ≤ 100*exp 6)).trans_eq (by ring)
    apply a.trans
    apply (mul_le_mul_of_nonneg_right
      (show (800:ℝ) ≤ exp 800 by linarith only [Real.add_one_le_exp 800]) (exp_pos 6).le).trans
    rw [← exp_add]
    exact t.tiny (by norm_num)
  rw [Gap287.Signed.height,le_div_iff₀ (by positivity),← mul_assoc]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow (V*C),Real.sq_sqrt (by positivity),Real.sq_sqrt u.le]
  calc
    _ ≤ small X^2 * ((small X^2*(V*C))*(U*V)) := by gcongr
    _ = small X^4 * (V^2*C*U) := by ring
    _ ≤ C * (V^2*C*U) := by gcongr
    _ = (V*C)^2 * U := by ring

structure Alignment (s : Column.Sizes) (X U V D C G : ℝ) (o : Bars (log X)) : Prop where
  level : o.SizesAt (log s.Q) (log s.D) (log s.F) (log s.J)
    (log U) (log V) (log C) (log D) (log s.G)
  base : |log s.A - (o.a+o.b)| ≤ Bars.margin (log X)
  gcd : o.c+o.d-Bars.margin (log X) ≤ log G
  large : 1 ≤ G
  cap : (s.α:ℝ) ≤ small X
  α : 0 < s.α
  freq : (s.Q:ℝ) ≤ X
  u : 1 < U
  v : 1 ≤ V
  d : 1 ≤ D
  c : 1 ≤ C
  ux : U ≤ X
  vx : V ≤ X
  dx : D ≤ X
  cx : C ≤ X
  speed : C ≤ small X*U*D

theorem log_max1 {r : ℝ} (p : 0 < r) : log (max 1 r) = max 0 (log r) := by
  rcases le_total 1 r with x|x
  · rw [max_eq_right x,max_eq_right (log_nonneg x)]
  rw [max_eq_left x,log_one,max_eq_left (log_nonpos p.le x)]

variable {o : Bars (log X)} (p : Alignment s X U V D C G o)

include p t in
theorem mature : Envelope s X U V D C G := by
  have y := p.level
  have gp := zero_lt_one.trans_le p.large
  have a : 0 < (s.α:ℝ) := Nat.cast_pos.mpr p.α
  have f : 0 < (s.F:ℝ) := Nat.cast_pos.mpr s.fp
  have b : 0 < (s.A:ℝ) := Nat.cast_pos.mpr s.ap
  have j : 0 < (s.J:ℝ) := Nat.cast_pos.mpr s.jp
  have d : 1 ≤ (s.D:ℝ) := by exact_mod_cast s.dp
  have e := zero_lt_one.trans_le d
  have z : log 16+log s.α ≤ Bars.margin (log X) := by
    have z₀ := Real.log_le_log (by norm_num : (0:ℝ) < 16) (t.up (by norm_num))
    have z₁ := Real.log_le_log a p.cap
    rw [t.log_small] at z₀ z₁
    unfold Bars.margin
    unfold eta at z₀ z₁
    linarith only [z₀,z₁,t.huge]
  have h := o.top_bound y p.gcd (Real.log_nonneg d) z
    (show log s.A ≤ o.a+o.b+Bars.margin (log X) by linarith only [(abs_le.mp p.base).2])
  have u := zero_lt_one.trans p.u
  have v := zero_lt_one.trans_le p.v
  have w := zero_lt_one.trans_le (show 1 ≤ ceiling s G from le_max_left ..)
  have l : ceiling s G ≤ U*V ∧ ceiling s G ≤ X := by
    rw [← Real.log_le_log_iff w (by positivity),← Real.log_le_log_iff w t.pos,
      ceiling,log_max1 (by positivity),Real.log_div (by positivity) (by positivity)]
    simp (disch := positivity) only [Real.log_mul,Real.log_pow]
    push_cast
    exact h
  have r : Ranges eta X U V D C (ceiling s G) :=
    ⟨by norm_num [eta],by norm_num [eta],t.x,p.u,p.v,p.d,p.c,le_max_left ..,p.ux,p.vx,p.dx,p.cx,l.2⟩
  exact ⟨r,l.1,p.speed,large_height t r (o.edges y).2.2.1 l.1,p.freq⟩

include p t in
theorem sharp :
    2*log s.F ≤ log s.A ∧ log s.F+log s.J ≤ log s.A ∧
    log 16+log s.J+2*log s.D ≤ log s.A := by
  have a := (abs_le.mp p.base).1
  obtain ⟨_,_,_,_,_,e,f,h,_⟩ := o.edges p.level
  have v := o.positive
  have j := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16)
  unfold Bars.margin at a
  refine ⟨by linarith,by linarith,?_⟩
  linarith only [h,a,v,j,t.huge]

end Gap287.G41.Detector.Chart
end G41DetectAlign
