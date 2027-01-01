import G41Lattice
import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-! The physical change of coordinates, annuli and actual Fourier
transform bound for the coupled four-variable amplitude. -/
noncomputable section
namespace Gap287.G41.Transform
open Real Finset MeasureTheory Column _root_.Gap287.G41.Lattice Trace TraceSum
open scoped FourierTransform ENNReal
set_option maxHeartbeats 3000000

abbrev Space := EuclideanSpace ℝ (Fin 4)

variable {L V : ℝ} {s : Sizes} {p : Box} {e : Entry} {j : ℕ}

def longitudinal (J b m x : ℕ) (a c : ℤ) : ℝ :=
  J*((a:ℝ)-c)/((x:ℝ)*b*m)

def transverse (J b m R y : ℕ) (c : ℤ) : ℝ :=
  J*(c:ℝ)/((y:ℝ)*b*m*R)

def omega4 (s : Sizes) (p : Box) (e : Entry) : Space :=
  !₂[longitudinal s.J p.b p.m e.x e.r₁ e.r₂,transverse s.J p.b p.m s.R e.y e.r₂,
     longitudinal s.J p.b p.n e.x e.s₁ e.s₂,transverse s.J p.b p.n s.R e.y e.s₂]

/-- Identity for the shear h = Ju, h' = J(y/x)u - Jv/R. It is here
that the determinant frequency loses the potentially large R. -/
theorem shear {x y b m J R : ℕ} (xp : 0 < x) (yp : 0 < y) (bp : 0 < b)
    (mp : 0 < m) (rp : 0 < R) (a c : ℤ) (u v : ℝ) :
    ((a:ℝ)/(x*(b:ℝ)*m))*(J*u) -
    ((c:ℝ)/(y*(b:ℝ)*m))*(J*((y:ℝ)/x)*u-J*v/R) =
    longitudinal J b m x a c * u + transverse J b m R y c * v := by
  unfold longitudinal transverse
  field_simp
  ring

theorem bandFloor (s : Sizes) (h : 1 ≤ L) (j : ℕ) :
    s.Z*radius L j*s.A ≤ 2*(height s L j:ℝ)*s.J := by
  have lo : (1:ℝ) ≤ height s L j := by exact_mod_cast (grow s h j).2.2.1
  have jp : (0:ℝ) < s.J := by exact_mod_cast s.jp
  rw [← div_le_iff₀ jp]
  exact (Nat.lt_floor_add_one _).le.trans (by unfold height at *; linarith only [lo])

def Ratio (s : Sizes) (p : Box) :=
  16*((max p.m p.n:ℕ):ℝ) ≤ s.Z*((min p.m p.n:ℕ):ℝ)

def Inside (s : Sizes) (p : Box) (L : ℝ) (j : ℕ) (e : Entry) :=
  let H := p.b*max p.m p.n*height s L j*s.R
  let K := height s L j*(p.b*min p.m p.n)
  (e.r₁.natAbs ≤ H ∧ e.s₁.natAbs ≤ H) ∧
  (e.r₂.natAbs ≤ H ∧ e.s₂.natAbs ≤ H) ∧
  (e.r₂-e.r₁).natAbs ≤ K ∧ (e.s₂-e.s₁).natAbs ≤ K

theorem linear {x m C : ℕ} (xm : x ≤ 2*s.A)
    (cap : m ≤ max p.m p.n)
    (h : 1 ≤ L) (ratio : Ratio s p)
    {t : ℤ} (small : s.J*(t.natAbs:ℝ) ≤ 2*radius L j * (x*p.b:ℝ) * m * C) :
    2*t.natAbs ≤ height s L j*(p.b*min p.m p.n)*C := by
  have jp : (0:ℝ) < s.J := by exact_mod_cast s.jp
  have xp' : (x:ℝ) ≤ 2*s.A := by exact_mod_cast xm
  have mp' : 16*(m:ℝ) ≤ s.Z*((min p.m p.n:ℕ):ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr cap) (by norm_num)) ratio
  have st := (grow s h j).1
  have np : 0 ≤ radius L j := by linarith only [st]
  have mx : 16*(m:ℝ)*x ≤ s.Z*((min p.m p.n:ℕ):ℝ)*(2*s.A) :=
    mul_le_mul mp' xp' (by positivity) ((by positivity : 0 ≤ 16*(m:ℝ)).trans mp')
  have u := mul_le_mul_of_nonneg_right mx (show (0:ℝ) ≤ radius L j * p.b * C by positivity)
  have v := mul_le_mul_of_nonneg_right (bandFloor s h j)
    (show (0:ℝ) ≤ ((min p.m p.n:ℕ):ℝ)*p.b*C by positivity)
  have goal : 2*(t.natAbs:ℝ) ≤ (height s L j:ℝ)*(p.b*((min p.m p.n:ℕ):ℝ))*C := by
    apply le_of_mul_le_mul_left _ jp
    linarith only [u,v,small,show 0 ≤ s.J*(t.natAbs:ℝ) by positivity]
  exact_mod_cast goal

theorem windowSide (h : 1 ≤ L) (ratio : Ratio s p)
    {x y m : ℕ} (xp : 0 < x) (yp : 0 < y)
    (xm : x ≤ 2*s.A) (ym : y ≤ 2*s.A) (mp : 0 < m)
    (cap : m ≤ max p.m p.n) {a c : ℤ}
    (diff : |longitudinal s.J p.b m x a c| ≤ 2*radius L j)
    (cross : |transverse s.J p.b m s.R y c| ≤ 2*radius L j) :
    let H := p.b*max p.m p.n*height s L j*s.R
    let K := height s L j*(p.b*min p.m p.n)
    a.natAbs ≤ H ∧ c.natAbs ≤ H ∧ (c-a).natAbs ≤ K := by
  have bp := p.bp
  have rp := s.rp
  rw [longitudinal,abs_div,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_pos (by positivity : (0:ℝ) < x*(p.b:ℝ)*m),div_le_iff₀ (by positivity)] at diff
  rw [transverse,abs_div,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_pos (by positivity : (0:ℝ) < y*(p.b:ℝ)*m*s.R),div_le_iff₀ (by positivity)] at cross
  have d := linear (j := j) (C := 1) (t := c-a) xm cap h ratio (by
    rw [← Int.cast_natCast (R := ℝ) (c-a).natAbs,Int.natCast_natAbs,Int.cast_abs,Int.cast_sub,abs_sub_comm]
    push_cast;linarith only [diff])
  have b := linear (j := j) (C := s.R) (t := c) ym cap h ratio (by
    rw [← Int.cast_natCast (R := ℝ) c.natAbs,Int.natCast_natAbs,Int.cast_abs];linarith only [cross])
  have k : height s L j*(p.b*min p.m p.n)*s.R ≤ p.b*max p.m p.n*height s L j*s.R := by
    rw [mul_comm (height s L j)]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (min_le_max ..)))
  have g : height s L j*(p.b*min p.m p.n)*1 ≤ height s L j*(p.b*min p.m p.n)*s.R :=
    Nat.mul_le_mul_left _ rp
  have z := Int.natAbs_sub_le c (c-a)
  rw [sub_sub_cancel] at z
  dsimp only
  omega

theorem large (h : 1 ≤ L) (ratio : Ratio s p)
    (xp : 0 < e.x) (yp : 0 < e.y) (xm : e.x ≤ 2*s.A) (ym : e.y ≤ 2*s.A)
    (out : ¬Inside s p L j e) : L * 2^(j+1) ≤ ‖omega4 s p e‖ := by
  by_contra! small
  have cap (i : Fin 4) : |omega4 s p e i| ≤ 2*radius L j := by
    rw [← Real.norm_eq_abs]
    apply le_trans (PiLp.norm_apply_le (omega4 s p e) i)
    exact small.le.trans (le_of_eq (by unfold radius;ring))
  have a := windowSide (a := e.r₁) (c := e.r₂) h ratio xp yp xm ym p.mp (le_max_left ..)
    (j := j) (cap 0) (cap 1)
  have b := windowSide (a := e.s₁) (c := e.s₂) h ratio xp yp xm ym p.np (le_max_right ..)
    (j := j) (cap 2) (cap 3)
  exact out ⟨⟨a.1,b.1⟩,⟨a.2.1,b.2.1⟩,a.2.2,b.2.2⟩

structure Smooth (L V : ℝ) (f : Space → ℂ) : Prop where
  diff : ContDiff ℝ ((8:ℕ∞) : WithTop ℕ∞) f
  integ : ∀ i : ℕ, i ≤ 8 → Integrable (fun x => ‖iteratedFDeriv ℝ i f x‖)
  bound : ∀ i : ℕ, i ≤ 8 → (∫ x, ‖iteratedFDeriv ℝ i f x‖) ≤ V/4096*L^i

variable {f : Space → ℂ}

/-- The cost of the logarithmic twists stays in the derivative bounds. -/
theorem power (vp : 0 ≤ V) (h : 1 ≤ L) (fs : Smooth L V f)
    {n : ℕ} (hn : n ≤ 8) (w : Space) : ‖w‖^n * ‖𝓕 f w‖ ≤ V*L^n := by
  have a := Real.pow_mul_norm_iteratedFDeriv_fourier_le
    (K := 0) (N := 8) (k := 0) (n := n) fs.diff
    (by
      intro k i hk hi
      have e : k = 0 := by exact_mod_cast nonpos_iff_eq_zero.mp hk
      have b : i ≤ 8 := by exact_mod_cast hi
      simpa only [e,pow_zero,one_mul] using fs.integ i b)
    (by norm_num) (by exact_mod_cast hn) w
  simp only [pow_zero,one_mul,Nat.cast_zero,mul_zero,zero_add,norm_iteratedFDeriv_zero] at a
  apply le_trans a
  let D := range (0+1) ×ˢ range (n+1)
  have c : (∑ p ∈ D, ∫ x : Space, ‖x‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 f x‖) ≤
      ∑ _p ∈ D, V/4096*L^n := by
    apply sum_le_sum
    intro p hp
    obtain ⟨l,r⟩ := mem_product.mp hp
    have lo : p.1 = 0 := by simpa using l
    have hi : p.2 ≤ n := Nat.le_of_lt_succ (mem_range.mp r)
    simp only [lo,pow_zero,one_mul]
    exact (fs.bound p.2 (hi.trans hn)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h hi) (by positivity))
  have card : (D.card:ℝ) ≤ 9 := by
    unfold D
    rw [card_product,card_range,card_range,zero_add,one_mul]
    exact_mod_cast (show n+1 ≤ 9 by omega)
  rw [sum_const,nsmul_eq_mul] at c
  have q := c.trans (mul_le_mul_of_nonneg_right card
    (show 0 ≤ V/4096 * L^n by positivity))
  have t : (2:ℝ)^n ≤ 256 := by
    exact le_trans (pow_le_pow_right₀ (by norm_num) hn) (by norm_num)
  have b := mul_le_mul_of_nonneg_left q (show 0 ≤ (2:ℝ)^n by positivity)
  apply le_trans b
  linarith only [mul_le_mul_of_nonneg_right t (show 0 ≤ V*L^n by positivity),
    show 0 ≤ V*L^n by positivity]

theorem transform (vp : 0 ≤ V) (h : 1 ≤ L) (fs : Smooth L V f)
    (w : Space) (cut : j = 0 ∨ L*2^j ≤ ‖w‖) :
    ‖𝓕 f w‖ ≤ V/(2^j:ℝ)^8 := by
  rcases cut with rfl|lt
  · simpa using power vp h fs (n := 0) (by decide) w
  · have z := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) lt 8) (norm_nonneg (𝓕 f w))
    rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < L^8)
    rw [mul_pow] at z
    linarith only [z,power vp h fs (n := 8) le_rfl w]

theorem dyadic {m n u : ℕ} (lo : u ≤ m) (hi : m ≤ 8*u)
    (lo' : u ≤ n) (hi' : n ≤ 8*u) :
    16*((max m n:ℕ):ℝ) ≤ 128*((min m n:ℕ):ℝ) := by
  have q : max m n ≤ 8 * min m n :=
    le_trans (max_le hi hi') (Nat.mul_le_mul_left _ (le_min lo lo'))
  have b : ((max m n:ℕ):ℝ) ≤ 8*((min m n:ℕ):ℝ) := by exact_mod_cast q
  linarith only [b]

theorem ratio (a : Outer s L j) (guard : 128 ≤ s.Z) {i : Index}
    (hi : i ∈ a.set) {q : ℕ} (hq : q ∈ a.qs i) : Ratio s (a.boxes i q) := by
  have b := a.upper i hi
  have c := a.inner i hi q hq
  simp only [admissible,interval,mem_Icc] at b c
  obtain ⟨_,⟨ql,qu⟩,⟨xl,xu⟩,⟨yl,yu⟩,⟨zl,zu⟩,⟨tl,tu⟩,_⟩ := b
  obtain ⟨_,_,hm,hn,_⟩ := a.fixed i hi q hq
  obtain ⟨cl,cu⟩ := c
  apply le_trans _ (mul_le_mul_of_nonneg_right guard
    (Nat.cast_nonneg ((a.boxes i q).m.min (a.boxes i q).n)))
  rw [hm,hn]
  refine dyadic (u := s.Δ*s.Q*s.D*s.D) ?_ ?_ ?_ ?_
  · gcongr
  · rw [show 8*(s.Δ*s.Q*s.D*s.D) = s.Δ*(2*s.Q)*(2*s.D)*(2*s.D) by ring]
    gcongr
  · gcongr
  · rw [show 8*(s.Δ*s.Q*s.D*s.D) = s.Δ*(2*s.Q)*(2*s.D)*(2*s.D) by ring]
    gcongr

/-- Inverted amplitudes may be complex and may couple the two copies. -/
structure Physical (s : Sizes) (L : ℝ) (j : ℕ) extends Outer s L j where
  points : Index → ℕ → Finset Raw
  amp : Index → ℕ → Raw → Space → ℂ
  guards : ∀ i ∈ set, ∀ q ∈ qs i, ∀ r ∈ points i q, let p := boxes i q
    Legal p r ∧ Inside s p L j (code p r) ∧
    (∀ t, j = t+1 → ¬Inside s p L t (code p r)) ∧
    s.A^2*(r.x.gcd r.y) ≤ r.x*r.y*s.G
  smooth : ∀ i ∈ set, ∀ q ∈ qs i, ∀ r ∈ points i q, Smooth L s.V (amp i q r)

def jacobian (s : Sizes) := (s.J:ℝ)^4/(s.R:ℝ)^2

def Physical.band (d : Physical s L j) (h : 1 ≤ L) (guard : 128 ≤ s.Z) : Band s L j where
  toOuter := d.toOuter
  points := d.points
  value := fun i q r =>
    𝓕 (d.amp i q r) (omega4 s (d.boxes i q) (code (d.boxes i q) r)) * jacobian s
  support := by
    intro i hi q hq r hr
    obtain ⟨legal,inner,_,fac⟩ := d.guards i hi q hq r hr
    refine ⟨legal,?_,fac⟩
    obtain ⟨_,_,_,_,_,_,u,v⟩ := d.fixed i hi q hq
    unfold Within
    rw [u,v]
    exact inner
  decay := by
    intro i hi q hq r hr
    obtain ⟨legal,_,out,_⟩ := d.guards i hi q hq r hr
    have jp : 0 ≤ jacobian s := by unfold jacobian;positivity
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg jp]
    apply mul_le_mul_of_nonneg_right _ jp
    apply transform s.vp h (d.smooth i hi q hq r hr)
    rcases j with _|t
    · exact Or.inl rfl
    · have a := (d.fixed i hi q hq).1
      exact Or.inr (large h (ratio d.toOuter guard hi hq) legal.x.1 legal.y.1
        (legal.x.2.trans_eq a) (legal.y.2.trans_eq a) (out t rfl))

def positiveBand (d : Band s L j) : Band s L j :=
  {d with
   value := fun i q r => (‖d.value i q r‖:ℂ)
   decay := by
     intro i hi q hq r hr
     rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
     exact d.decay i hi q hq r hr}

def absolute (d : Band s L j) :=
  ∑ i ∈ d.set, ∑ q ∈ d.qs i, ∑ r ∈ d.points i q,
    ‖d.value i q r / (den (d.boxes i q) (code (d.boxes i q) r):ℂ)‖

theorem absSum (d : Band s L j) : ‖(positiveBand d).sum‖ = absolute d := by
  have val : (positiveBand d).sum = (absolute d:ℂ) := by
    simp only [Band.sum,positiveBand,absolute,Complex.ofReal_sum,norm_div,Complex.norm_natCast,
      Complex.ofReal_div,Complex.ofReal_natCast]
  have non : 0 ≤ absolute d := by unfold absolute;positivity
  rw [val,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg non]

theorem complete {k : ℕ} {x : ℝ} (g : Scale s k x) (h : 1 ≤ L) (guard : 128 ≤ s.Z)
    (d : ∀ j, Physical s L j) :
    Summable (fun j => absolute ((d j).band h guard)) ∧
    ∑' j, absolute ((d j).band h guard) ≤ 8/7*Column.price s*L^(33/8 : ℝ) ∧
    ‖∑' j, ((d j).band h guard).sum‖ ≤ 8/7*Column.price s*L^(33/8 : ℝ) := by
  have t := summed g h (fun j => positiveBand ((d j).band h guard))
  have sum := t.1.norm
  simp only [absSum] at sum t
  exact ⟨sum,t.2.1,(summed g h (fun j => (d j).band h guard)).2.2⟩

#print axioms shear
#print axioms bandFloor
#print axioms linear
#print axioms windowSide
#print axioms large
#print axioms power
#print axioms transform
#print axioms dyadic
#print axioms ratio
#print axioms absSum
#print axioms complete
end Gap287.G41.Transform
