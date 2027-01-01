import G41Modular
import G41Spacing
import G41Projection

/-! Algebra on the enlarged rectangle and at the frequencies of the
    second trace. Keep the exterior data out of the enlarged sum. -/
namespace Gap287.G41.Bridge
open Gap287.G41.Projection
set_option maxHeartbeats 3000000

variable {p : Base} {r r' : Row} {s : Split}
variable {c z Z I I' m : ℤ}

/-- A single inner phase at any c. -/
def inner (p : Base) (r : Row) (c I : ℤ) : ℚ :=
  ((p.α*p.t*r.k*I:ℤ):ℚ)/(r.a₂*c:ℤ)

/-- Only the original record needs Shared and Legal. -/
theorem removeExterior (hs : Shared p) (hr : Legal p r)
    (hi : p.Δ*r.a₁*p.z*I ≡ 1 [ZMOD r.a₂*p.c]) :
    Same (input p r) (outside p + inner p r p.c I) := by
  have main := oneRow hs hr (l₁ := 1) (l₂ := 1) (u := p.Δ*r.a₁)
    (v := r.a₂) (mul_one _).symm (mul_one _).symm one_ne_zero hi
  simpa only [mul_one,inner] using main

/-- Only these equations from the frequency indices are needed
after extension, even when c,z have no original short variables. -/
structure Retain (p : Base) (r : Row) : Prop where
  frozen : r.h ≡ p.j*r.a [ZMOD p.R]
  split : r.h = p.j*r.a + p.d₁*p.d₂*r.k

theorem retain (p : Base) (r : Row) (fr : r.h ≡ p.j*r.a [ZMOD p.R]) :
    ∃ k, Retain p {r with k := k} := by
  obtain ⟨k,hk⟩ := quotient p r fr
  exact ⟨k,fr,hk⟩

/-- Arbitrary free integers c,z. Store them in the two product fields
using a factor 1 purely to apply the joint unit equivalence. -/
theorem units (f : Factors s r r') (hc : IsCoprime (s.U p) s.V) :
    IsCoprime (s.U p*z) (s.V*c) ↔
    IsCoprime (p.Δ*r.a₁*z) (r.a₂*c) ∧ IsCoprime (p.Δ*r'.a₁*z) (r'.a₂*c) := by
  let p' := { p with n := c, m := z, b₁ := 1, b₂ := 1 }
  have h := jointUnit (p := p') f hc
  simpa only [p',Split.U,Base.c,Base.z,mul_one] using h

theorem restricted {e : ℤ} (non : r.a₂*c ≠ 0) (he : e ≠ 0)
    (h₁ : s.U p = p.Δ*r.a₁*m) (h₂ : s.V = r.a₂*e)
    (hz : s.U p*z*Z ≡ 1 [ZMOD s.V*c]) (hi : p.Δ*r.a₁*z*I ≡ 1 [ZMOD r.a₂*c]) :
    Same (inner p r c I) (((p.α*p.t*r.k*(m*e)*Z:ℤ):ℚ)/(s.V*c:ℤ)) := by
  rw [h₁,h₂,show p.Δ*r.a₁*m*z = m*(p.Δ*r.a₁*z) by ring,
    mul_right_comm r.a₂ e c] at hz
  have inv := shrink hz hi
  have eq := sameDiv non (inv.symm.mul_left (p.α*p.t*r.k))
  unfold inner
  rw [h₂,mul_right_comm r.a₂ e c]
  convert eq using 1
  have a : (e:ℚ) ≠ 0 := by exact_mod_cast he
  have b : ((r.a₂*c:ℤ):ℚ) ≠ 0 := by exact_mod_cast non
  rw [Int.cast_mul (r.a₂*c)]
  field_simp
  push_cast
  ring

/-- The determinant and its reduced quotient use no exterior CRT record. -/
theorem quotientAfter (h₀ : Retain p r) (h₁ : Retain p r') (f : Factors s r r')
    (hD : p.d₁*p.d₂ ≠ 0) (hg : IsCoprime (p.q*p.Δ) s.G) :
    r.h*r'.a-r'.h*r.a = p.d₁*p.d₂*s.G*s.det r r' ∧
    p.q*p.Δ ∣ s.det r r' ∧ s.F*r.h - s.E*r'.h = s.det r r'*(p.d₁*p.d₂) := by
  have eq : s.F*r.h - s.E*r'.h = s.det r r'*(p.d₁*p.d₂) := by
    rw [h₀.split,h₁.split,(pieces f).1,(pieces f).2]
    unfold Split.det
    ring
  have det : r.h*r'.a-r'.h*r.a = p.d₁*p.d₂*s.G*s.det r r' := by
    rw [(pieces f).1,(pieces f).2]
    linear_combination s.G*eq
  refine ⟨det,?_,eq⟩
  have a := h₀.frozen.mul_right r'.a
  have b := h₁.frozen.mul_right r.a
  rw [mul_right_comm p.j r'.a] at b
  obtain ⟨w,hw⟩ := Int.modEq_iff_dvd.mp (b.trans a.symm)
  rw [det] at hw
  apply hg.dvd_of_dvd_mul_left
  refine ⟨w,mul_left_cancel₀ hD ?_⟩
  unfold Base.R Base.P at hw
  linear_combination hw

/-- The two arbitrary individual inverses need not agree as integers.
The joint inverse recovers both modulo the respective denominators. -/
theorem enlarged (f : Factors s r r') (hc : IsCoprime (s.U p) s.V)
    (non : s.V*c ≠ 0)
    (hi : p.Δ*r.a₁*z*I ≡ 1 [ZMOD r.a₂*c])
    (hi' : p.Δ*r'.a₁*z*I' ≡ 1 [ZMOD r'.a₂*c]) :
    ∃ Z, s.U p*z*Z ≡ 1 [ZMOD s.V*c] ∧
      Same (inner p r c I-inner p r' c I') (((p.α*p.t*s.det r r'*Z:ℤ):ℚ)/(s.V*c:ℤ)) := by
  have cop {a b i : ℤ} (h : a*i ≡ 1 [ZMOD b]) : IsCoprime a b := by
    obtain ⟨x,hx⟩ := Int.modEq_iff_dvd.mp h
    exact ⟨i,x,by linear_combination -hx⟩
  obtain ⟨Z,y,hy⟩ := (units f hc).mpr ⟨cop hi,cop hi'⟩
  have hz : s.U p*z*Z ≡ 1 [ZMOD s.V*c] :=
    Int.modEq_iff_dvd.mpr ⟨y,by linear_combination -hy⟩
  have lv : s.V = r.a₂*s.f₂ := by rw [f.a₂]; rfl
  have rv : s.V = r'.a₂*s.e₂ := by unfold Split.V; rw [f.a₂']; ring
  have n₁ : r.a₂*c ≠ 0 := by
    rw [lv,mul_right_comm] at non
    exact (mul_ne_zero_iff.mp non).1
  have n₂ : r'.a₂*c ≠ 0 := by
    rw [rv,mul_right_comm] at non
    exact (mul_ne_zero_iff.mp non).1
  obtain ⟨i,hh⟩ := restricted (m := s.f₁) n₁ f.f₂
    (by unfold Split.U; rw [f.a₁]; ring) lv hz hi
  obtain ⟨j,hh'⟩ := restricted (m := s.e₁) n₂ f.e₂
    (by unfold Split.U; rw [f.a₁']; ring) rv hz hi'
  refine ⟨Z,hz,i-j,?_⟩
  rw [Int.cast_sub,← hh,← hh']
  unfold Split.det Split.E Split.F
  push_cast
  ring

/-- Frequencies before reducing by integral Poisson frequencies. The
sign of the second coordinate is taken outside the representatives. -/
def phase (x y b q D z i : ℕ) (a : ℤ) : ℚ :=
  ((a*z:ℤ):ℚ)/(x*y*b*D:ℕ) + (i:ℚ)/(q*D:ℕ)

def Represents (x y b q D z i : ℕ) (a r t : ℤ) :=
  Same ((r:ℚ)/((x*b:ℕ)*(q*D:ℕ):ℤ)) (y*phase x y b q D z i a) ∧
  Same ((t:ℚ)/((y*b:ℕ)*(q*D:ℕ):ℤ)) (x*phase x y b q D z i a)

lemma modDiv {n a b : ℤ} (hn : n ≠ 0) :
    Same ((a:ℚ)/n) ((b:ℚ)/n) ↔ a ≡ b [ZMOD n] := by
  refine ⟨?_,sameDiv hn⟩
  rintro ⟨k,hk⟩
  have non : (n:ℚ) ≠ 0 := by exact_mod_cast hn
  rw [← sub_div,div_eq_iff non] at hk
  have eq : a-b=k*n := by exact_mod_cast hk
  exact (Int.modEq_iff_dvd.mpr ⟨k,by rw [eq,mul_comm]⟩ : b ≡ a [ZMOD n]).symm

/-- The rational linear phase on the integer frequencies yields
exactly the two congruences fed to the modular count. -/
theorem residuePair {x y b q D z i : ℕ} {a r t : ℤ}
    (xp : 0 < x) (yp : 0 < y) (bp : 0 < b) (qp : 0 < q) (dp : 0 < D) :
    Represents x y b q D z i a r t ↔
    Trace.Side (q*D) x y b (q*a) z i r t := by
  let w : ℤ := (q:ℤ)*a*z + i*(x*b:ℕ)*(y:ℤ)
  have first : y*phase x y b q D z i a = (w:ℚ) / ((x*b:ℕ)*(q*D:ℕ):ℤ) := by
    unfold phase w
    push_cast
    field_simp
  have second : x*phase x y b q D z i a = (w:ℚ) / ((y*b:ℕ)*(q*D:ℕ):ℤ) := by
    unfold phase w
    push_cast
    field_simp
  unfold Represents
  rw [first,second,modDiv (by positivity),modDiv (by positivity)]
  rfl

/-- Recover the modulus when the gcd already occurs in the level. -/
theorem reducedModulus (x y b : ℕ) :
    Trace.level x y b * Nat.gcd x y = x*y*b := by
  unfold Trace.level
  rw [Nat.lcm_mul_right, mul_right_comm, mul_comm (x.lcm y),Nat.gcd_mul_lcm]

private lemma recover {x d : ℕ} {a g e : ℤ} (hg : 0 < g) (h : (d:ℤ) = g)
    (hx : a = x) (he : a = g*e) (hd : d ∣ x) :
    ((x/d:ℕ):ℤ) = e := by
  apply mul_left_cancel₀ hg.ne'
  rw [← he, hx, ← h, ← Nat.cast_mul,Nat.mul_div_cancel' hd]

/-- With a nonzero determinant the actual reduced triple satisfies the
equation, divisor and overlap tests from the spacing argument. -/
theorem toSpacing {x y D : ℕ}
    (h₀ : Retain p r) (h₁ : Retain p r') (f : Factors s r r')
    (hx : r.a = x) (hy : r'.a = y) (hd : p.d₁*p.d₂ = D)
    (hD : p.d₁*p.d₂ ≠ 0) (hg : IsCoprime (p.q*p.Δ) s.G)
    (pos : 0 < s.G) (hgc : r.a.gcd r'.a = s.G.natAbs)
    (hn : r.h*r'.a-r'.h*r.a ≠ 0) (hat : p.α*p.t ≠ 0) :
    Spacing.Eqn (Spacing.a₀ (x,y)) (Spacing.b₀ (x,y)) (s.det r r') ⟨r.h,r'.h,D⟩ ∧
    s.det r r' ≠ 0 ∧ p.q*p.Δ ∣ s.det r r' ∧
    x ∣ (s.U p*s.V).natAbs ∧ y ∣ (s.U p*s.V).natAbs ∧
    p.t.natAbs ∣ (p.α*p.t*s.det r r').natAbs ∧ (p.α*p.t*s.det r r').natAbs ≠ 0 := by
  have gc : ((x.gcd y:ℕ):ℤ) = s.G := by
    rw [hx,hy,Int.gcd_eq_natAbs,Int.natAbs_natCast,Int.natAbs_natCast] at hgc
    rw [hgc,Int.natCast_natAbs,abs_of_pos pos]
  have ea : ((Spacing.a₀ (x,y)):ℤ) = s.E :=
    recover pos gc hx (pieces f).1 (Nat.gcd_dvd_left ..)
  have eb : ((Spacing.b₀ (x,y)):ℤ) = s.F :=
    recover pos gc hy (pieces f).2 (Nat.gcd_dvd_right ..)
  obtain ⟨d,q,w⟩ := quotientAfter h₀ h₁ f hD hg
  have ne : s.det r r' ≠ 0 := by
    intro he
    exact hn (by rw [d,he,mul_zero])
  obtain ⟨a,b⟩ := (level p f).2.2.2
  rw [hx] at a
  rw [hy] at b
  refine ⟨?_,ne,q,?_,?_,Int.natAbs_dvd_natAbs.mpr (dvd_mul_of_dvd_left
    (dvd_mul_left ..) _),Int.natAbs_ne_zero.mpr (mul_ne_zero hat ne)⟩
  · unfold Spacing.Eqn
    rw [ea,eb]
    rw [hd] at w
    exact w
  · simpa only [Int.natAbs_natCast] using (Int.natAbs_dvd_natAbs.mpr a)
  · simpa only [Int.natAbs_natCast] using (Int.natAbs_dvd_natAbs.mpr b)

/-- The modulus on the second trace is a multiple of the level uv.
The rotation numerator is still xyb, not that smaller modulus. -/
theorem actualModulus {x y b b₀ : ℕ} (f : Factors s r r')
    (hx : r.a = x) (hy : r'.a = y)
    (pos : 0 < s.G) (hgc : r.a.gcd r'.a = s.G.natAbs)
    (hb : (b:ℤ) = p.Δ*b₀) :
    ((Trace.level x y b):ℤ) = s.U p*s.V*b₀ := by
  have gc : ((x.gcd y:ℕ):ℤ) = s.G := by
    rw [hx,hy,Int.gcd_eq_natAbs,Int.natAbs_natCast,Int.natAbs_natCast] at hgc
    rw [hgc,Int.natCast_natAbs,abs_of_pos pos]
  have lv := (level p f).2.2.1
  rw [hx,hy] at lv
  apply mul_right_cancel₀ pos.ne'
  calc
    _ = ((Trace.level x y b * Nat.gcd x y:ℕ):ℤ) := by rw [Nat.cast_mul,gc]
    _ = _ := by
      rw [reducedModulus,Nat.cast_mul,Nat.cast_mul,hb]
      linear_combination -((b₀:ℤ)*lv)

#print axioms removeExterior
#print axioms retain
#print axioms units
#print axioms restricted
#print axioms quotientAfter
#print axioms enlarged
#print axioms residuePair
#print axioms reducedModulus
#print axioms toSpacing
#print axioms actualModulus
end Gap287.G41.Bridge
