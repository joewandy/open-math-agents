import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Cleared phases and the reduced determinant of (10). -/
namespace Gap287.G41.Projection
set_option maxHeartbeats 4000000

/-- Equality modulo one of rational phases. -/
def Same (x y : ℚ) := ∃ k : ℤ, x-y = (k:ℚ)

section
variable {a b c d e h i j m n s t w x z α β : ℤ}

lemma sameDiv (hn : n ≠ 0) (eq : a ≡ b [ZMOD n]) :
    Same ((a:ℚ)/n) ((b:ℚ)/n) := by
  obtain ⟨q,hq⟩ := Int.modEq_iff_dvd.mp eq.symm
  refine ⟨q,?_⟩
  have hn' : (n:ℚ) ≠ 0 := by exact_mod_cast hn
  rw [← sub_div,← Int.cast_sub,hq,Int.cast_mul]
  field_simp

/-- An inverse can be projected to a divisor without inverting the
discarded factor modulo the new modulus. -/
lemma shrink (h₁ : a*b*i ≡ 1 [ZMOD c*d]) (h₂ : b*j ≡ 1 [ZMOD c]) :
    a*i ≡ j [ZMOD c] := by
  have q := (h₁.of_mul_right d).mul_right j
  rw [mul_assoc a b i,show a*(b*i)*j = (b*j)*(a*i) by ring,one_mul] at q
  exact (by simpa only [one_mul] using (h₂.mul_right (a*i)).symm :
    a*i ≡ b*j*(a*i) [ZMOD c]).trans q

/-- At the frozen outside residue j, the correction on the other
column is invisible. This statement also applies to the other column
after interchanging p,d and the two correction coefficients. -/
theorem correct {p f : ℤ} (hp : IsCoprime f p) (hf : f ∣ z*a)
    (old : n*x ≡ α [ZMOD f]) (target : n*x ≡ β [ZMOD p])
    (coef : n*z*d*e ≡ β-α [ZMOD p]) (fr : h ≡ j*a [ZMOD p]) :
    n*(h*x - z*a*d*j*e - z*a*p*j*w) ≡ h*α [ZMOD f*p] := by
  apply Int.modEq_iff_dvd.mpr
  apply hp.mul_dvd
  · obtain ⟨q,hq⟩ := Int.modEq_iff_dvd.mp old
    obtain ⟨r,hr⟩ := hf
    refine ⟨h*q + n*r*(d*j*e+p*j*w),?_⟩
    linear_combination h*hq + n*(d*j*e+p*j*w)*hr
  · have aux := ((target.mul_left h).sub ((fr.symm).mul coef))
    have g : n*(h*x - z*a*d*j*e) ≡ h*α [ZMOD p] := by
      convert aux using 1 <;> ring
    obtain ⟨q,hq⟩ := Int.modEq_iff_dvd.mp g
    refine ⟨q + n*z*a*j*w,?_⟩
    linear_combination hq

/-- Signed CRT identity. No inverse of n modulo b is used. -/
theorem defaultClass
    (left : n*x ≡ α [ZMOD s*a]) (right : m*x ≡ α [ZMOD b])
    (dif : n-m = s*t) (unit : IsCoprime (b*n) s)
    (inv : a*m*i ≡ 1 [ZMOD b*n]) :
    n*x ≡ α + s*a*(α*t*i) [ZMOD (s*a)*(b*n)] := by
  obtain ⟨q,hq⟩ := Int.modEq_iff_dvd.mp left.symm
  obtain ⟨r,hr⟩ := Int.modEq_iff_dvd.mp right.symm
  have div : b*n ∣ a*m*q - α*t := by
    apply unit.dvd_of_dvd_mul_left
    refine ⟨r,?_⟩
    linear_combination -m*hq + n*hr + α*dif
  have aux : q ≡ α*t*i [ZMOD b*n] := by
    have eq := (Int.modEq_iff_dvd.mpr div).symm.mul_right i
    rw [show a*m*q*i = a*m*i*q by ring] at eq
    exact (by simpa only [one_mul] using (inv.mul_right q).symm :
      q ≡ a*m*i*q [ZMOD b*n]).trans eq
  rw [show n*x = α+s*a*q by linear_combination hq]
  exact (aux.mul_left' (c := s*a)).add_left α

end

/-- All data fixed before the square. n,m are the two short integers.
β is the combined target at q, Δ and d₁ on n. γ is that at d₂ on m. -/
structure Base where
  n : ℤ
  m : ℤ
  s : ℤ
  q : ℤ
  Δ : ℤ
  d₁ : ℤ
  d₂ : ℤ
  b₁ : ℤ
  b₂ : ℤ
  α : ℤ
  β : ℤ
  γ : ℤ
  t : ℤ
  j : ℤ
  C₁ : ℤ
  C₂ : ℤ
  I : ℤ

def Base.P (p : Base) := p.q*p.Δ*p.d₁
def Base.S (p : Base) := p.s*p.q
def Base.Y (p : Base) := p.s*p.b₁*p.b₂
def Base.c (p : Base) := p.n*p.b₂
def Base.z (p : Base) := p.m*p.b₁
def Base.R (p : Base) := p.P*p.d₂

structure Row where
  a₁ : ℤ
  a₂ : ℤ
  h : ℤ
  x : ℤ
  J : ℤ
  k : ℤ

def Row.a (r : Row) := r.a₁*r.a₂
def A (p : Base) (r : Row) := p.Δ*r.a₁*p.d₁*p.b₁
def B (p : Base) (r : Row) := r.a₂*p.d₂*p.b₂
def L (p : Base) (r : Row) := p.S*A p r*B p r
def adj (p : Base) (r : Row) :=
  r.h*r.x - p.Y*r.a*p.d₂*p.j*p.C₁ - p.Y*r.a*p.P*p.j*p.C₂

structure Shared (p : Base) : Prop where
  diff : p.n-p.m = p.S*p.t
  left : p.n*p.Y*p.d₂*p.C₁ ≡ p.β-p.α [ZMOD p.P]
  right : p.m*p.Y*p.P*p.C₂ ≡ p.γ-p.α [ZMOD p.d₂]
  ext : p.Δ*p.d₁*p.z*p.I ≡ 1 [ZMOD p.d₂*p.c]

structure Legal (p : Base) (r : Row) : Prop where
  nz : L p r*p.n ≠ 0
  clear₁ : IsCoprime (p.s*p.b₁*r.a₁) p.P
  clear₂ : IsCoprime (p.b₂*r.a₂) p.d₂
  clearS : IsCoprime (B p r*p.n) p.S
  main₁ : p.n*r.x ≡ p.α [ZMOD p.s*p.b₁*r.a₁]
  main₂ : p.m*r.x ≡ p.α [ZMOD p.b₂*r.a₂]
  aux₁ : p.n*r.x ≡ p.β [ZMOD p.P]
  aux₂ : p.m*r.x ≡ p.γ [ZMOD p.d₂]
  frozen : r.h ≡ p.j*r.a [ZMOD p.R]
  inv : A p r*p.m*r.J ≡ 1 [ZMOD B p r*p.n]
  split : r.h = p.j*r.a + p.d₁*p.d₂*r.k

variable {p : Base} {r r' : Row}

theorem correctedClass (s₀ : Shared p) (h₀ : Legal p r) :
    p.n*adj p r ≡ r.h*p.α + p.S*A p r*(r.h*p.α*p.t*r.J)
      [ZMOD (p.S*A p r)*(B p r*p.n)] := by
  apply defaultClass _ _ s₀.diff h₀.clearS h₀.inv
  · have hl : p.s*p.b₁*r.a₁ ∣ p.Y*r.a :=
      ⟨p.b₂*r.a₂,by unfold Base.Y Row.a; ring⟩
    have eq := correct (w := p.C₂) h₀.clear₁ hl h₀.main₁ h₀.aux₁ s₀.left
      (h₀.frozen.of_mul_right p.d₂)
    rw [show p.S*A p r = p.s*p.b₁*r.a₁*p.P by unfold Base.S Base.P A; ring]
    exact eq
  · have hr : p.b₂*r.a₂ ∣ p.Y*r.a :=
      ⟨p.s*p.b₁*r.a₁,by unfold Base.Y Row.a; ring⟩
    have eq := correct (w := p.C₁) h₀.clear₂ hr h₀.main₂ h₀.aux₂ s₀.right
      (h₀.frozen.of_mul_left p.P)
    rw [show B p r = p.b₂*r.a₂*p.d₂ by unfold B; ring,adj,sub_right_comm]
    exact eq

variable {l₁ l₂ u v Z : ℤ}

/-- l₁,l₂ are the complementary factors after removing the respective
gcds. The two inverses on the right are common to both copies. -/
theorem projected (s₀ : Shared p) (h₀ : Legal p r)
    (hu : u = p.Δ*r.a₁*l₁) (hv : v = r.a₂*l₂)
    (hz : u*p.z*Z ≡ 1 [ZMOD v*p.c]) :
    r.h*r.J ≡ p.j*r.a₂*p.I + r.k*p.d₂*l₁*Z [ZMOD B p r*p.n] := by
  have first : r.a₁*r.J ≡ p.I [ZMOD p.d₂*p.c] := by
    refine shrink (d := r.a₂) ?_ s₀.ext
    convert h₀.inv using 1 <;> simp only [A,B,Base.z,Base.c] <;> ring
  have second : p.d₁*r.J ≡ l₁*Z [ZMOD r.a₂*p.c] := by
    have hz' : p.Δ*r.a₁*p.z*(l₁*Z) ≡ 1 [ZMOD r.a₂*p.c] := by
      rw [hu,hv,mul_right_comm r.a₂ l₂] at hz
      rw [show p.Δ*r.a₁*p.z*(l₁*Z) = p.Δ*r.a₁*l₁*p.z*Z by ring]
      exact hz.of_mul_right l₂
    refine shrink (d := p.d₂) ?_ hz'
    convert h₀.inv using 1 <;> simp only [A,B,Base.z,Base.c] <;> ring
  have f := (first.mul_left' (c := r.a₂)).mul_left p.j
  have g := (second.mul_left' (c := p.d₂)).mul_left r.k
  rw [show p.d₂*(r.a₂*p.c) = r.a₂*(p.d₂*p.c) by ring] at g
  rw [h₀.split]
  convert f.add g using 1 <;> (try simp only [B,Base.c,Row.a]) <;> ring

/-- The small fraction has been subtracted in this definition.
No bound on the error of dropping it is asserted here. -/
def input (p : Base) (r : Row) : ℚ :=
  ((r.h*r.x:ℤ):ℚ)/(L p r) - ((r.h*p.α:ℤ):ℚ)/(L p r*p.n:ℤ)

def outside (p : Base) : ℚ :=
  ((p.j*p.C₁:ℤ):ℚ)/p.P + ((p.j*p.C₂:ℤ):ℚ)/p.d₂ +
  ((p.α*p.t*p.j*p.I:ℤ):ℚ)/(p.d₂*p.c:ℤ)

private lemma divideSum {d a b c x y : ℤ}
    (ab : a*(b*c) ≠ 0) (hd : d ≠ 0) :
    ((a*x+b*y:ℤ):ℚ)/(a*(b*c):ℤ) =
    (x:ℚ)/(b*c:ℤ) + ((d*y:ℤ):ℚ)/(a*d*c:ℤ) := by
  obtain ⟨ha,hbc⟩ := mul_ne_zero_iff.mp ab
  obtain ⟨hb,hc⟩ := mul_ne_zero_iff.mp hbc
  have aa : (a:ℚ) ≠ 0 := by exact_mod_cast ha
  have bb : (b:ℚ) ≠ 0 := by exact_mod_cast hb
  have cc : (c:ℚ) ≠ 0 := by exact_mod_cast hc
  have dd : (d:ℚ) ≠ 0 := by exact_mod_cast hd
  push_cast
  field_simp

private lemma linearFrac {x y L n m : ℤ} (hn : L*n ≠ 0) :
    ((n*(x-y)-m:ℤ):ℚ)/(L*n:ℤ) =
    ((x:ℚ)/L - (m:ℚ)/(L*n:ℤ)) - (y:ℚ)/L := by
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hn
  have aa : (L:ℚ) ≠ 0 := by exact_mod_cast ha
  have bb : (n:ℚ) ≠ 0 := by exact_mod_cast hb
  push_cast
  field_simp
  ring

private lemma peel {a b x : ℤ} (hn : a*b ≠ 0) :
    ((a*x:ℤ):ℚ)/(a*b:ℤ) = (x:ℚ)/b := by
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hn
  have aa : (a:ℚ) ≠ 0 := by exact_mod_cast ha
  have bb : (b:ℚ) ≠ 0 := by exact_mod_cast hb
  push_cast
  field_simp

private lemma correctedFrac (h₀ : Legal p r) :
    ((p.n*adj p r-r.h*p.α:ℤ):ℚ)/(L p r*p.n:ℤ) =
    input p r - (((p.j*p.C₁:ℤ):ℚ)/p.P + ((p.j*p.C₂:ℤ):ℚ)/p.d₂) := by
  rw [adj,sub_sub,linearFrac h₀.nz]
  unfold input
  congr 1
  have id₁ : L p r = p.Y*r.a*p.d₂*p.P := by
    unfold L Base.Y Row.a Base.P Base.S A B
    ring
  have id₂ : L p r = p.Y*r.a*p.P*p.d₂ := by rw [id₁]; ring
  have hl := (mul_ne_zero_iff.mp h₀.nz).1
  rw [Int.cast_add,add_div,mul_assoc _ p.j p.C₁,mul_assoc _ p.j p.C₂]
  congr 1
  · rw [id₁]
    exact peel (id₁ ▸ hl)
  · rw [id₂]
    exact peel (id₂ ▸ hl)

/-- Before subtraction, isolate the term depending on the inner factors.
The other three fractions depend only on Base. -/
theorem oneRow (s₀ : Shared p) (h₀ : Legal p r)
    (hu : u = p.Δ*r.a₁*l₁) (hv : v = r.a₂*l₂) (ht : l₂ ≠ 0)
    (hz : u*p.z*Z ≡ 1 [ZMOD v*p.c]) :
    Same (input p r)
      (outside p + ((p.α*p.t*r.k*l₁*l₂*Z:ℤ):ℚ)/(v*p.c:ℤ)) := by
  have step := projected s₀ h₀ hu hv hz
  have ret := correctedClass s₀ h₀
  have eq : p.n*adj p r-r.h*p.α ≡
       p.S*A p r*(p.α*p.t*(p.j*r.a₂*p.I + r.k*p.d₂*l₁*Z)) [ZMOD L p r*p.n] := by
    rw [L,mul_assoc (p.S*A p r) (B p r) p.n]
    have aux := (step.mul_left (p.α*p.t)).mul_left' (c := p.S*A p r)
    rw [show p.α*p.t*(r.h*r.J) = r.h*p.α*p.t*r.J by ring] at aux
    apply Int.ModEq.trans _ aux
    simpa only [add_sub_cancel_left] using ret.sub_right (r.h*p.α)
  have main := sameDiv h₀.nz eq
  have tot : (p.S*A p r)*(B p r*p.n) ≠ 0 := by
    rw [← mul_assoc]
    exact h₀.nz
  rw [correctedFrac h₀] at main
  have pe := peel (x := p.α*p.t*(p.j*r.a₂*p.I + r.k*p.d₂*l₁*Z)) tot
  rw [← mul_assoc (p.S*A p r) (B p r) p.n] at pe
  rw [show p.S*A p r*B p r = L p r from rfl] at pe
  rw [pe] at main
  have bn : B p r*p.n = r.a₂*(p.d₂*p.c) := by unfold B Base.c; ring
  have clear := (mul_ne_zero_iff.mp tot).2
  rw [bn] at clear

  have better : ((p.α*p.t*(p.j*r.a₂*p.I + r.k*p.d₂*l₁*Z):ℤ):ℚ)/(B p r*p.n:ℤ) =
      ((p.α*p.t*p.j*p.I:ℤ):ℚ)/(p.d₂*p.c:ℤ) + ((p.α*p.t*r.k*l₁*l₂*Z:ℤ):ℚ)/(v*p.c:ℤ) := by
    have part := divideSum (x := p.α*p.t*p.j*p.I) (y := p.α*p.t*r.k*l₁*Z)
      (a := r.a₂) (b := p.d₂) (c := p.c) clear ht
    rw [hv,bn,show p.α*p.t*(p.j*r.a₂*p.I+r.k*p.d₂*l₁*Z) =
      r.a₂*(p.α*p.t*p.j*p.I)+p.d₂*(p.α*p.t*r.k*l₁*Z) by ring,part,
      show l₂*(p.α*p.t*r.k*l₁*Z) = p.α*p.t*r.k*l₁*l₂*Z by ring]
  rw [better] at main
  obtain ⟨q,hq⟩ := main
  refine ⟨q,?_⟩
  unfold outside
  rw [← hq]
  ring

/-- For fixed exterior data remove the two gcds separately. -/
structure Split where
  g₁ : ℤ
  g₂ : ℤ
  e₁ : ℤ
  e₂ : ℤ
  f₁ : ℤ
  f₂ : ℤ

def Split.G (s : Split) := s.g₁*s.g₂
def Split.E (s : Split) := s.e₁*s.e₂
def Split.F (s : Split) := s.f₁*s.f₂
def Split.U (s : Split) (p : Base) := p.Δ*s.g₁*s.e₁*s.f₁
def Split.V (s : Split) := s.g₂*s.e₂*s.f₂
def Split.det (s : Split) (r r' : Row) := r.k*s.F-r'.k*s.E

structure Factors (s : Split) (r r' : Row) : Prop where
  a₁ : r.a₁ = s.g₁*s.e₁
  a₂ : r.a₂ = s.g₂*s.e₂
  a₁' : r'.a₁ = s.g₁*s.f₁
  a₂' : r'.a₂ = s.g₂*s.f₂
  e₂ : s.e₂ ≠ 0
  f₂ : s.f₂ ≠ 0

variable {s : Split}

lemma pieces (f : Factors s r r') : r.a = s.G*s.E ∧ r'.a = s.G*s.F := by
  unfold Row.a Split.G Split.E Split.F
  rw [f.a₁,f.a₂,f.a₁',f.a₂']
  constructor <;> ring

theorem commonFactor (f : Factors s r r')
    (h₁ : IsCoprime s.e₁ s.f₁) (h₂ : IsCoprime s.e₂ s.f₂)
    (h₃ : IsCoprime s.e₁ s.f₂) (h₄ : IsCoprime s.e₂ s.f₁) :
    r.a.gcd r'.a = s.G.natAbs := by
  have cop : IsCoprime s.E s.F := (h₁.mul_right h₃).mul_left (h₄.mul_right h₂)
  rw [(pieces f).1,(pieces f).2,Int.gcd_eq_natAbs,Int.natAbs_mul,Int.natAbs_mul,
    Nat.gcd_mul_left,(Int.isCoprime_iff_nat_coprime.mp cop).gcd_eq_one,mul_one]

theorem level (p : Base) (f : Factors s r r') :
    s.U p*s.V = p.Δ*r.a*s.F ∧ s.U p*s.V = p.Δ*r'.a*s.E ∧
    s.U p*s.V*s.G = p.Δ*r.a*r'.a ∧ r.a ∣ s.U p*s.V ∧ r'.a ∣ s.U p*s.V := by
  rw [(pieces f).1,(pieces f).2]
  unfold Split.U Split.V Split.G Split.E Split.F
  refine ⟨?_,?_,?_,⟨p.Δ*s.f₁*s.f₂,?_⟩,⟨p.Δ*s.e₁*s.e₂,?_⟩⟩ <;> ring

theorem determinant (h₀ : Legal p r) (h₁ : Legal p r') (f : Factors s r r') :
    r.h*r'.a-r'.h*r.a = p.d₁*p.d₂*s.G*s.det r r' := by
  rw [h₀.split,h₁.split,(pieces f).1,(pieces f).2]
  unfold Split.det
  ring

/-- Exact phase after opening the square. The result works also at
zero determinant, when the right-hand phase is an integer. -/
theorem twoRows (s₀ : Shared p) (h₀ : Legal p r) (h₁ : Legal p r')
    (f : Factors s r r') (hz : s.U p*p.z*Z ≡ 1 [ZMOD s.V*p.c]) :
    Same (input p r-input p r') (((p.α*p.t*s.det r r'*Z:ℤ):ℚ)/(s.V*p.c:ℤ)) := by
  have h := oneRow s₀ h₀ (l₁ := s.f₁) (by unfold Split.U; rw [f.a₁]; ring)
    (by unfold Split.V; rw [f.a₂]) f.f₂ hz
  have h' := oneRow s₀ h₁ (l₁ := s.e₁) (by unfold Split.U; rw [f.a₁']; ring)
    (by unfold Split.V; rw [f.a₂']; ring) f.e₂ hz
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := h'
  refine ⟨i-j,?_⟩
  rw [Int.cast_sub,← hi,← hj]
  unfold Split.det Split.E Split.F
  push_cast
  ring

/-- The selections at a fixed representative of the rotation. -/
def Joins (M a b h k j : ℤ) :=
  0 ≤ j ∧ j < M ∧ h ≡ j*a [ZMOD M] ∧ k ≡ j*b [ZMOD M]

section
variable {M a b h k i j : ℤ}

theorem uniqueClass (ha : IsCoprime M a)
    (hi : Joins M a b h k i) (hj : Joins M a b h k j) : i = j := by
  have same : i ≡ j [ZMOD M] := by
    apply Int.modEq_iff_dvd.mpr
    apply ha.dvd_of_dvd_mul_right
    rw [sub_mul]
    exact Int.modEq_iff_dvd.mp (hi.2.2.1.symm.trans hj.2.2.1)
  exact (Int.emod_eq_of_lt hi.1 hi.2.1).symm.trans
    (Eq.trans same (Int.emod_eq_of_lt hj.1 hj.2.1))

/-- Summing the common residue over one full period imposes exactly
one divisibility test, with multiplicity one on surviving pairs. -/
theorem projection (hp : 0 < M) (ha : IsCoprime M a) :
    M ∣ h*b-k*a ↔ ∃! j, Joins M a b h k j := by
  constructor
  · intro hd
    have ha' := ha
    obtain ⟨x,y,hx⟩ := ha'
    let j := h*y % M
    have hj : h ≡ j*a [ZMOD M] := by
      have mod : h*y ≡ j [ZMOD M] := (Int.emod_emod ..).symm
      apply Int.ModEq.trans _ (mod.mul_right a)
      exact Int.modEq_iff_dvd.mpr ⟨-(x*h),by linear_combination h*hx⟩
    have hk : k ≡ j*b [ZMOD M] := by
      apply Int.modEq_iff_dvd.mpr
      apply ha.dvd_of_dvd_mul_right
      obtain ⟨v,hv⟩ := hd
      obtain ⟨w,hw⟩ := Int.modEq_iff_dvd.mp hj
      exact ⟨v+b*w,by linear_combination hv + b*hw⟩
    have out : Joins M a b h k j := ⟨Int.emod_nonneg _ hp.ne',Int.emod_lt_of_pos _ hp,hj,hk⟩
    exact ⟨j,out,fun _ hi => uniqueClass ⟨x,y,hx⟩ hi out⟩
  · rintro ⟨j,hj,_⟩
    have h₁ := hj.2.2.1.mul_right b
    have h₂ := hj.2.2.2.mul_right a
    rw [mul_right_comm j b a] at h₂
    exact Int.modEq_iff_dvd.mp (h₂.trans h₁.symm)

end

/-- Under disjoint colors across the two sides, the joint unit test
is equivalent to the two separate tests after taking out the exterior. -/
theorem jointUnit (f : Factors s r r') (clr : IsCoprime (s.U p) s.V) :
    IsCoprime (s.U p*p.z) (s.V*p.c) ↔
      IsCoprime (p.Δ*r.a₁*p.z) (r.a₂*p.c) ∧
      IsCoprime (p.Δ*r'.a₁*p.z) (r'.a₂*p.c) := by
  rw [f.a₁,f.a₂,f.a₁',f.a₂']
  constructor
  · intro h
    unfold Split.U Split.V at h
    refine ⟨(h.of_isCoprime_of_dvd_left ⟨s.f₁,?_⟩).of_isCoprime_of_dvd_right ⟨s.f₂,?_⟩,
      (h.of_isCoprime_of_dvd_left ⟨s.e₁,?_⟩).of_isCoprime_of_dvd_right ⟨s.e₂,?_⟩⟩ <;> ring
  · rintro ⟨ha,hb⟩
    have u : IsCoprime (s.U p) p.c := by
      unfold Split.U
      rw [mul_assoc p.Δ s.g₁ s.e₁]
      exact ha.of_mul_left_left.of_mul_right_right.mul_left
        hb.of_mul_left_left.of_mul_left_right.of_mul_left_right.of_mul_right_right
    have v : IsCoprime p.z s.V :=
      ha.of_mul_left_right.of_mul_right_left.mul_right
        hb.of_mul_left_right.of_mul_right_left.of_mul_right_right
    exact (clr.mul_right u).mul_left (v.mul_right ha.of_mul_left_right.of_mul_right_right)

/-- The reduced determinant still contains the full shared auxiliary
factor. This supplies the divisibility used to count splittings. -/
theorem stillDivides (h₀ : Legal p r) (h₁ : Legal p r') (f : Factors s r r')
    (hD : p.d₁*p.d₂ ≠ 0) (hg : IsCoprime (p.q*p.Δ) s.G) :
    p.q*p.Δ ∣ s.det r r' := by
  have a := h₀.frozen.mul_right r'.a
  have b := h₁.frozen.mul_right r.a
  rw [mul_right_comm p.j r'.a] at b
  obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp (b.trans a.symm)
  rw [determinant h₀ h₁ f] at hz
  apply hg.dvd_of_dvd_mul_left
  refine ⟨z,mul_left_cancel₀ hD ?_⟩
  unfold Base.R Base.P at hz
  linear_combination hz

/-- A direct route from the two rows to the divided output, keeping
both factors of the level. No preassigned inverse of uz is needed. -/
theorem reducedPhase (s₀ : Shared p) (h₀ : Legal p r) (h₁ : Legal p r')
    (f : Factors s r r') (clr : IsCoprime (s.U p) s.V)
    (hD : p.d₁*p.d₂ ≠ 0) (hg : IsCoprime (p.q*p.Δ) s.G)
    (ha : IsCoprime (p.Δ*r.a₁*p.z) (r.a₂*p.c))
    (hb : IsCoprime (p.Δ*r'.a₁*p.z) (r'.a₂*p.c)) :
    ∃ Z lam : ℤ,
      s.U p*p.z*Z ≡ 1 [ZMOD s.V*p.c] ∧
      p.q*p.Δ ∣ lam ∧
      r.h*r'.a-r'.h*r.a = p.d₁*p.d₂*s.G*lam ∧
      s.U p*s.V*s.G = p.Δ*r.a*r'.a ∧
      r.a ∣ s.U p*s.V ∧ r'.a ∣ s.U p*s.V ∧
      Same (input p r-input p r') (((p.α*p.t*lam*Z:ℤ):ℚ)/(s.V*p.c:ℤ)) := by
  obtain ⟨Z,y,hy⟩ := (jointUnit f clr).mpr ⟨ha,hb⟩
  have hz : s.U p*p.z*Z ≡ 1 [ZMOD s.V*p.c] :=
    Int.modEq_iff_dvd.mpr ⟨y,by linear_combination -hy⟩
  have lv := (level p f).2.2
  exact ⟨Z,s.det r r',hz,stillDivides h₀ h₁ f hD hg,determinant h₀ h₁ f,lv.1,
    lv.2.1,lv.2.2,twoRows s₀ h₀ h₁ f hz⟩

section

/-- Compatibility at the intersection. The first target alone fixes the
second one under this condition, which permits distinct targets. -/
theorem intersection {D n m x l r : ℤ}
    (hn : IsCoprime D n) (first : n*x ≡ l [ZMOD D]) :
    m*x ≡ r [ZMOD D] ↔ l*m ≡ r*n [ZMOD D] := by
  have eq := first.mul_right m
  rw [show n*x*m = m*x*n by ring] at eq
  constructor
  · intro h
    exact eq.symm.trans (h.mul_right n)
  · intro e
    apply Int.modEq_iff_dvd.mpr
    apply hn.dvd_of_dvd_mul_right
    rw [sub_mul]
    exact Int.modEq_iff_dvd.mp (eq.trans e)

theorem solve {M n : ℤ} (hu : IsCoprime n M) (t : ℤ) : ∃ C, n*C ≡ t [ZMOD M] := by
  obtain ⟨x,y,h⟩ := hu
  exact ⟨x*t,Int.modEq_iff_dvd.mpr ⟨y*t,by linear_combination -t*h⟩⟩

/-- Each frozen frequency has a quotient k with the specified sign. -/
theorem quotient (p : Base) (r : Row) (fr : r.h ≡ p.j*r.a [ZMOD p.R]) :
    ∃ k, r.h = p.j*r.a + p.d₁*p.d₂*k := by
  obtain ⟨q,hq⟩ := Int.modEq_iff_dvd.mp fr.symm
  unfold Base.R Base.P at hq
  exact ⟨p.q*p.Δ*q,by linear_combination hq⟩

/-- Only the own-column unit tests are needed in the inner coefficient.
The other restrictions here belong to the exterior and the colors. -/
theorem freeUnits (p : Base) (r : Row)
    (colors : IsCoprime (p.Δ*r.a₁) (r.a₂*p.b₂))
    (fix : IsCoprime p.Δ p.n) (fix' : IsCoprime p.b₁ r.a₂)
    (out : IsCoprime p.z p.c) :
    IsCoprime (p.Δ*r.a₁*p.z) (r.a₂*p.c) ↔
      IsCoprime r.a₁ p.n ∧ IsCoprime r.a₂ p.m := by
  constructor
  · intro g
    exact ⟨g.of_mul_left_left.of_mul_left_right.of_mul_right_right.of_mul_right_left,
      g.of_mul_left_right.of_mul_right_left.of_mul_left_left.symm⟩
  · rintro ⟨a,b⟩
    have h := colors.of_mul_right_left.mul_right
      ((fix.mul_left a).mul_right colors.of_mul_right_right)
    exact h.mul_left ((b.symm.mul_left fix').mul_right out)

end

#print axioms correct
#print axioms defaultClass
#print axioms correctedClass
#print axioms projected
#print axioms oneRow
#print axioms commonFactor
#print axioms level
#print axioms determinant
#print axioms twoRows
#print axioms uniqueClass
#print axioms projection
#print axioms jointUnit
#print axioms stillDivides
#print axioms reducedPhase
#print axioms intersection
#print axioms solve
#print axioms quotient
#print axioms freeUnits
end Gap287.G41.Projection
