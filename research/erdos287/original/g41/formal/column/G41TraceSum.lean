import G41Modular
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Sum the two independent sets of auxiliary and frequency choices in
    the reduced, second geometric trace. Real and complex norms are taken
    only after fixing the actual rotations and the complete denominators. -/

noncomputable section
namespace Gap287.G41.TraceSum
open Finset Trace
set_option maxHeartbeats 2500000

/-- Absolute values on one pair of signed windows. All seven varying
indices besides b/Δ and q are retained, including both auxiliary products. -/
structure Index where
  b : ℕ
  q' : ℕ
  d₁ : ℕ
  d₂ : ℕ
  d₃ : ℕ
  d₄ : ℕ
  t : ℕ
  t' : ℕ
  deriving DecidableEq

def interval (n : ℕ) := Icc n (2*n)

def admissible (B Q D F : ℕ) (i : Index) :=
  i.b ∈ interval B ∧ i.q' ∈ interval Q ∧
  i.d₁ ∈ interval D ∧ i.d₂ ∈ interval D ∧
  i.d₃ ∈ interval D ∧ i.d₄ ∈ interval D ∧
  i.t ∈ interval F ∧ i.t' ∈ interval F

variable {B Q D F A J R G X Y τ Δ α : ℕ} {S : Finset Index}

theorem choices (hp : 0 < B) (hq : 0 < Q) (hd : 0 < D) (hf : 0 < F)
    (h : ∀ i ∈ S, admissible B Q D F i) :
    S.card ≤ (2*B)*(2*Q)*(2*D)^4*(2*F)^2 := by
  let code (i : Index) := (i.b,i.q',i.d₁,i.d₂,i.d₃,i.d₄,i.t,i.t')
  let all := interval B ×ˢ interval Q ×ˢ interval D ×ˢ interval D ×ˢ
    interval D ×ˢ interval D ×ˢ interval F ×ˢ interval F
  have hle : S.card ≤ all.card := by
    apply card_le_card_of_injOn code
    · intro i hi
      change code i ∈ all
      simpa only [all,code,mem_product,admissible] using h i hi
    · intro i _ j _ he
      cases i; cases j
      simp only [code,Prod.mk.injEq] at he
      simp only [Index.mk.injEq]
      exact he
  have lim (v : ℕ) (hv : 0 < v) : (interval v).card ≤ 2*v := by
    rw [interval,Nat.card_Icc]
    omega
  simp only [all,card_product] at hle
  refine le_trans hle ?_
  calc
    _ ≤ 2*B * (2*Q * (2*D * (2*D * (2*D * (2*D * (2*F * (2*F))))))) := by
        gcongr <;> apply lim <;> assumption
    _ = _ := by ring

/-- The rotation moduli include the full products, and the geometric
modulus will be the least common multiple at the actual b = Δ i.b. -/
structure Blocks where
  qset : Index → Finset ℕ
  box : Index → ℕ → Box
  reps : Index → ℕ → Finset Entry

/-- Conditions before taking a modulus or summing over q. The common
guards X and Y bound the relative difference and product widths. -/
structure Good (s : Finset Index) (u : Blocks) (B Q D F A G X Y τ Δ α : ℕ) : Prop where
  outer : ∀ i ∈ s, admissible B Q D F i
  qs : ∀ i ∈ s, ∀ q ∈ u.qset i, q ∈ interval Q
  tau : ∀ i ∈ s, i.b.divisors.card ≤ τ
  b : ∀ i ∈ s, ∀ q ∈ u.qset i, (u.box i q).b = Δ*i.b
  m : ∀ i ∈ s, ∀ q ∈ u.qset i, (u.box i q).m = Δ*q*i.d₁*i.d₂
  n : ∀ i ∈ s, ∀ q ∈ u.qset i, (u.box i q).n = Δ*i.q'*i.d₃*i.d₄
  r : ∀ i ∈ s, ∀ q ∈ u.qset i, (u.box i q).r.natAbs = Δ*q*(α*i.t)
  bound : ∀ i ∈ s, ∀ q ∈ u.qset i, Budget (u.box i q) τ
  cap : ∀ i ∈ s, ∀ q ∈ u.qset i, (u.box i q).A ≤ 2*A
  widths : ∀ i ∈ s, ∀ q ∈ u.qset i, let p := u.box i q
    p.K ≤ X*(p.b*p.m) ∧ p.K ≤ X*(p.b*p.n) ∧ p.H*p.H ≤ Y*p.b
  hits : ∀ i ∈ s, ∀ q ∈ u.qset i, ∀ e ∈ u.reps i q, Fits (u.box i q) e
  /-- G pays also for the ratio of the two product windows. -/
  factors : ∀ i ∈ s, ∀ q ∈ u.qset i, ∀ e ∈ u.reps i q,
    A^2*(e.x.gcd e.y) ≤ e.x*e.y*G

def amount (u : Blocks) (s : Finset Index) :=
  ∑ i ∈ s, ∑ q ∈ u.qset i, (u.reps i q).card

def tab (A X Y τ : ℕ) := 16*τ^2*A^2 + 72*τ^2*A*X^2 + 54*τ^3*Y*X^2

variable {u : Blocks}

theorem total (h : Good S u B Q D F A G X Y τ Δ α)
    (bp : 0 < B) (qp : 0 < Q) (dp : 0 < D) (fp : 0 < F)
    (xp : 1 ≤ X) (yp : 1 ≤ Y) :
    amount u S ≤ 1024 * B * Q^2 * D^4 * F^3 * α * Δ * τ * tab A X Y τ := by
  let Z := tab A X Y τ * (Δ*(τ*(2*Q))*(α*(2*F)))
  have each (i : Index) (hi : i ∈ S) : ∑ q ∈ u.qset i, (u.reps i q).card ≤ Z := by
    have ip := h.outer i hi
    obtain ⟨hb,_,_,_,_,_,ht,_⟩ := ip
    rw [interval,mem_Icc] at hb ht
    have pos := bp.trans_le hb.1
    apply le_trans (averageCount (S := u.qset i) (Q := 2*Q) (U := tab A X Y τ)
      (family := u.box i) (choices := u.reps i) (Δ := Δ) (f := α*i.t)
      pos ?_ (h.b i hi) ?_ (h.r i hi) (h.bound i hi) ?_ (h.hits i hi))
    · unfold Z
      gcongr
      · exact h.tau i hi
      · exact ht.2
    · intro q hq
      have z := mem_Icc.mp (h.qs i hi q hq)
      exact ⟨qp.trans_le z.1,z.2⟩
    · intro q hq
      rw [h.m i hi q hq]
      exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
    · intro q hq
      obtain ⟨w1,w2,w3⟩ := h.widths i hi q hq
      apply le_trans (uniformScale τ (h.cap i hi q hq) xp yp w1 w2 w3)
      unfold tab
      exact le_of_eq (by ring)
  calc
    _ ≤ ∑ _ ∈ S, Z := sum_le_sum each
    _ = S.card * Z := by rw [sum_const,smul_eq_mul]
    _ ≤ ((2*B)*(2*Q)*(2*D)^4*(2*F)^2) * Z := Nat.mul_le_mul_right _ (choices bp qp dp fp h.outer)
    _ = _ := by unfold Z;ring

def den (p : Box) (e : Entry) := p.m * p.n * level e.x e.y p.b

/-- The two additive averages and the 1/c of the second trace are all
retained. No divisor function for the unknown trace level occurs here. -/
theorem payment (h : Good S u B Q D F A G X Y τ Δ α)
    {i : Index} (hi : i ∈ S) {q : ℕ} (hq : q ∈ u.qset i)
    {e : Entry} (he : e ∈ u.reps i q) :
    (Δ*Q*D^2)^2 * (A^2*(Δ*B)) ≤ den (u.box i q) e * G := by
  have chk := h.outer i hi
  simp only [admissible,interval,mem_Icc] at chk
  obtain ⟨⟨hb,_⟩,⟨hq',_⟩,⟨hd1,_⟩,⟨hd2,_⟩,⟨hd3,_⟩,⟨hd4,_⟩,_⟩ := chk
  have hq0 := (mem_Icc.mp (h.qs i hi q hq)).1
  have hg := h.factors i hi q hq e he
  have id : level e.x e.y (Δ*i.b) * (e.x.gcd e.y) = e.x*e.y*(Δ*i.b) := by
    rw [level,Nat.lcm_mul_right,show (e.x.lcm e.y * (Δ*i.b)) * (e.x.gcd e.y) =
      e.x.gcd e.y * (e.x.lcm e.y) * (Δ*i.b) by ring,Nat.gcd_mul_lcm]
  have pd := Nat.gcd_pos_of_pos_left e.y (h.hits i hi q hq e he).xp
  have hl : A^2*(Δ*i.b) ≤ level e.x e.y (Δ*i.b) * G := by
    apply Nat.le_of_mul_le_mul_right _ pd
    calc
      _ = (A^2*(e.x.gcd e.y))*(Δ*i.b) := by ring
      _ ≤ (e.x*e.y*G)*(Δ*i.b) := by gcongr
      _ = _ := by rw [mul_right_comm (level ..),id]; ring
  rw [den,h.m i hi q hq,h.n i hi q hq,h.b i hi q hq,mul_assoc _ (level ..)]
  calc
    _ = (Δ*Q*D*D)*(Δ*Q*D*D)*(A*A*(Δ*B)) := by ring
    _ ≤ (Δ*q*i.d₁*i.d₂)*(Δ*i.q'*i.d₃*i.d₄)*(A^2*(Δ*i.b)) := by rw [sq A];gcongr
    _ ≤ _ := Nat.mul_le_mul_left _ hl

def trace (u : Blocks) (S : Finset Index) (w : Index → ℕ → Entry → ℂ) : ℂ :=
  ∑ i ∈ S, ∑ q ∈ u.qset i, ∑ e ∈ u.reps i q,
    w i q e / (den (u.box i q) e : ℂ)

theorem payOne {K L : ℕ} {z : ℂ} {V : ℝ}
    (hv : ‖z‖ ≤ V) (hc : K ≤ L * G) (hk : 0 < K) :
    ‖z / (L:ℂ)‖ ≤ V * G / K := by
  have cl : 0 < L := Nat.pos_of_mul_pos_right (hk.trans_le hc)
  have hh : (K:ℝ) ≤ (L:ℝ)*G := by exact_mod_cast hc
  have hl : (0:ℝ) < L := by exact_mod_cast cl
  have hp : (0:ℝ) < K := by exact_mod_cast hk
  rw [norm_div,Complex.norm_natCast,div_le_div_iff₀ hl hp]
  have vp : 0 ≤ V := (norm_nonneg _).trans hv
  calc
    _ ≤ V * ((L:ℝ)*G) := by gcongr
    _ = _ := by ring

lemma oneSum {ι : Type} {r : Finset ι} {f : ι → ℂ} {g : ι → ℝ}
    (h : ∀ i ∈ r, ‖f i‖ ≤ g i) :
    ‖∑ i ∈ r, f i‖ ≤ ∑ i ∈ r, g i :=
  le_trans (norm_sum_le _ _) (sum_le_sum h)

/-- Complex weights may depend arbitrarily on every index. -/
theorem combined (h : Good S u B Q D F A G X Y τ Δ α)
    (bp : 0 < B) (qp : 0 < Q) (dp : 0 < D) (fp : 0 < F)
    (xp : 1 ≤ X) (yp : 1 ≤ Y) (ap : 0 < A) (δp : 0 < Δ)
    {V : ℝ} {w : Index → ℕ → Entry → ℂ} (vp : 0 ≤ V)
    (wt : ∀ i ∈ S, ∀ q ∈ u.qset i, ∀ e ∈ u.reps i q, ‖w i q e‖ ≤ V) :
    ‖trace u S w‖ ≤ 1024 * V * F^3 * α * G * τ * tab A X Y τ / ((A:ℝ)^2 * Δ^2) := by
  let K := (Δ*Q*D^2)^2 * (A^2*(Δ*B))
  have pk : 0 < K := by unfold K;positivity
  let v := V * G / K
  have h1 : ‖trace u S w‖ ≤ ∑ i ∈ S, ∑ q ∈ u.qset i, ∑ _ ∈ u.reps i q, v := by
    apply oneSum
    intro i hi
    apply oneSum
    intro q hq
    apply oneSum
    intro e he
    exact payOne (wt i hi q hq e he) (payment h hi hq he) pk
  have vz : 0 ≤ v := by unfold v;positivity
  have h2 : ‖trace u S w‖ ≤ (amount u S : ℝ) * v := by
    simpa only [amount,Nat.cast_sum,Finset.sum_mul,sum_const,nsmul_eq_mul] using h1
  apply le_trans h2
  apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr
    (total h bp qp dp fp xp yp)) vz)
  apply le_of_eq
  unfold v K
  push_cast
  field_simp

/-- A single arithmetic upper bound for both varying rotation moduli. -/
def ceiling (B Q D Δ X R : ℕ) := (2*Δ*B)*(8*Δ*Q*D^2)^2*X^2*R^2

theorem widthCap {p : Box} (bmax : p.b ≤ 2*Δ*B)
    (mmax : p.m ≤ 8*Δ*Q*D^2) (nmax : p.n ≤ 8*Δ*Q*D^2)
    (freq : p.H ≤ p.b * max p.m p.n * X * R) :
    p.H*p.H ≤ ceiling B Q D Δ X R * p.b := by
  have mx := max_le mmax nmax
  calc
    p.H*p.H ≤ (p.b * (8*Δ*Q*D^2) * X * R)^2 := by
      rw [← sq]
      gcongr
      exact le_trans freq (by gcongr)
    _ = (p.b * (8*Δ*Q*D^2)^2 * X^2 * R^2)*p.b := by ring
    _ ≤ _ := by unfold ceiling;gcongr

/-- One side of a dyadic box in each main factor may be adjusted for
a stripped intersection by increasing the guards. X includes that cost. -/
theorem caps {i : Index} {q : ℕ} {p : Box}
    (i0 : admissible B Q D F i) (q0 : q ∈ interval Q)
    (hb : p.b = Δ*i.b) (hm : p.m = Δ*q*i.d₁*i.d₂) (hn : p.n = Δ*i.q'*i.d₃*i.d₄)
    (freq : p.H ≤ p.b * max p.m p.n * X * R) :
    p.H*p.H ≤ ceiling B Q D Δ X R * p.b := by
  simp only [admissible,interval,mem_Icc] at i0 q0
  obtain ⟨⟨_,b⟩,⟨_,q'⟩,⟨_,x⟩,⟨_,y⟩,⟨_,z⟩,⟨_,t⟩,_⟩ := i0
  apply widthCap _ _ _ freq
  · rw [hb,mul_comm 2 Δ,mul_assoc]
    gcongr
  · rw [hm,show 8*Δ*Q*D^2 = Δ*(2*Q)*(2*D)*(2*D) by ring]
    gcongr
    exact q0.2
  · rw [hn,show 8*Δ*Q*D^2 = Δ*(2*Q)*(2*D)*(2*D) by ring]
    gcongr

/-- The three products in (6), including the D^4 cost and the reduced
level, after cancelling both additive denominators. All variables in
this calculation are real. -/
theorem three (a f j r q d b x t δ z : ℝ)
    (ap : 0 < a) (jp : 0 < j) (rp : 1 ≤ r) (xp : 0 ≤ x)
    (tp : 0 ≤ t) (δp : 0 < δ) (bp : 0 ≤ b) (fp : 0 ≤ f)
    (zx : x*j ≤ z*a) :
    f^3 * (j^4 / r^2) *
      (16*t^2*a^2 + 72*t^2*a*x^2 + 54*t^3*((2*δ*b)*(8*δ*q*d^2)^2*x^2*r^2)*x^2) /
      (a^2*δ^2) ≤
    (16*t^2*f^3*j^4 + 72*t^2*f^3*a*z^2*j^2) / δ^2 +
      6912*t^3*f^3*δ*b*q^2*d^4*z^4*a^2 := by
  have xj : (x*j)^2 ≤ (z*a)^2 := by gcongr
  have xj4 : (x*j)^4 ≤ (z*a)^4 := by gcongr
  have rr : 1 ≤ r^2 := one_le_pow₀ rp
  have rp' : 0 < r := by linarith
  have h1 : 16*t^2*f^3*j^4*a^2 * 1 ≤ 16*t^2*f^3*j^4*a^2 * r^2 := by gcongr
  have h2 : 72*t^2*f^3*a*j^2 * (x*j)^2 * 1 ≤ 72*t^2*f^3*a*j^2 * (z*a)^2 * r^2 := by gcongr
  have h3 := mul_le_mul_of_nonneg_left xj4
    (show 0 ≤ 6912*t^3*f^3*δ^3*b*q^2*d^4*r^2 by positivity)
  field_simp
  linear_combination h1+h2+h3

theorem boost (a f j q d b t δ z c : ℝ)
    (ap : 0 < a) (jp : 0 < j) (fp : 0 < f) (tp : 1 ≤ t)
    (δp : 1 ≤ δ) (zp : 1 ≤ z) (cp : 1 ≤ c)
    (first : f^2 ≤ a) (mixed : f*j ≤ a) (gain : f^2*b*q^2*d^4 ≤ c*j^2) :
    (16*t^2*f^3*j^4 + 72*t^2*f^3*a*z^2*j^2) / δ^2 +
      6912*t^3*f^3*δ*b*q^2*d^4*z^4*a^2 ≤
      7000*t^3*δ*c*z^4*f*a^2*j^2 := by
  have tm : 0 < t := by linarith
  have dm : 0 < δ := by linarith
  have zm : 0 < z := by linarith
  have tc : 1 ≤ t*δ*c := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le tp δp) cp
  have h1 : 16*t^2*f*j^2 * (f*j)^2 * 1 ≤
      16*t^2*f*j^2 * a^2 * (t*δ*c*z^4) := by
    apply mul_le_mul _ (one_le_mul_of_one_le_of_one_le tc (one_le_pow₀ zp)) (by norm_num) (by positivity)
    gcongr
  have h2 : 72*t^2*f*a*j^2*z^2 * f^2 * 1 ≤
      72*t^2*f*a*j^2*z^2 * a * (t*δ*c*z^2) := by
    apply mul_le_mul _ (one_le_mul_of_one_le_of_one_le tc (one_le_pow₀ zp)) (by norm_num) (by positivity)
    gcongr
  have h3 := mul_le_mul_of_nonneg_left gain
    (show 0 ≤ 6912*t^3*f*δ*z^4*a^2 by positivity)
  apply le_trans (add_le_add_left
    (div_le_self (by positivity) (one_le_pow₀ δp)) _)
  linear_combination h1+h2+h3

/-- A whole dyadic block, including all varying moduli and both signs
fixed in advance. V carries Fourier decay and any extra splitting costs.
Z is the enlarged Fourier guard, G also pays for stripping factors,
and C allows endpoint factors in B.
Only the nontrivial range of the exceptional gain uses this estimate. -/
theorem weighted (h : Good S u B Q D F A G X (ceiling B Q D Δ X R) τ Δ α)
    (bp : 0 < B) (qp : 0 < Q) (dp : 0 < D) (fp : 0 < F)
    (xp : 1 ≤ X) (rp : 1 ≤ R) (ap : 0 < A) (δp : 0 < Δ)
    (jp : 0 < J) (tp : 1 ≤ τ)
    {C Z V : ℝ} {w : Index → ℕ → Entry → ℂ} (vp : 0 ≤ V) (cp : 1 ≤ C) (zp : 1 ≤ Z)
    (wt : ∀ i ∈ S, ∀ q ∈ u.qset i, ∀ e ∈ u.reps i q,
      ‖w i q e‖ ≤ V * ((J:ℝ)^4 / (R:ℝ)^2))
    (width : (X:ℝ) * J ≤ Z * A)
    (first : F^2 ≤ A) (mixed : F*J ≤ A) (gain : (F:ℝ)^2*B*Q^2*D^4 ≤ C*J^2) :
    ‖trace u S w‖ ≤ 7168000 * V * α * G * τ^4 * Δ * C * Z^4 * F * A^2 * J^2 := by
  have yp : 1 ≤ ceiling B Q D Δ X R := by
    unfold ceiling
    change 0 < _
    positivity
  have z := combined h bp qp dp fp xp yp ap δp (by positivity) wt
  have h1 := three (A:ℝ) F J R Q D B X τ Δ Z
    (by exact_mod_cast ap) (by exact_mod_cast jp) (by exact_mod_cast rp)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) width
  have h2 := boost (A:ℝ) F J Q D B τ Δ Z C
    (by exact_mod_cast ap) (by exact_mod_cast jp) (by exact_mod_cast fp)
    (by exact_mod_cast tp) (by exact_mod_cast (show 1 ≤ Δ from δp))
    zp cp (by exact_mod_cast first) (by exact_mod_cast mixed) gain
  have p := mul_le_mul_of_nonneg_left (h1.trans h2)
    (show (0:ℝ) ≤ 1024*V*α*G*τ by positivity)
  apply le_trans z
  unfold tab ceiling
  push_cast
  convert p using 1 <;> ring

/-- Bound an arbitrary list of contributions before amalgamating identical
entries. This permits different coefficients and rotations at one
frequency so long as the preimage mass is charged. -/
theorem sumWeights {ι : Type} {s : Finset ι} {z : ι → ℂ} {L : ℕ} {v : ℝ}
    (card : s.card ≤ L) (vp : 0 ≤ v) (hz : ∀ i ∈ s, ‖z i‖ ≤ v) :
    ‖∑ i ∈ s, z i‖ ≤ L * v := by
  apply le_trans (oneSum hz)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) vp

#print axioms choices
#print axioms total
#print axioms payment
#print axioms payOne
#print axioms combined
#print axioms widthCap
#print axioms caps
#print axioms three
#print axioms boost
#print axioms weighted
#print axioms sumWeights
end Gap287.G41.TraceSum
