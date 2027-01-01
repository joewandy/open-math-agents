import G41TraceSum
import G41Fourier

/-! Quantitative geometric-side estimate for a block at reduced level. -/
noncomputable section
namespace Gap287.G41.Column
open TraceSum Fourier MeasureTheory
set_option maxHeartbeats 3200000

/-- Lengths and caps on one block. The exceptional gain is a bound on
the modulus window B. The complementary case uses the ordinary estimate. -/
structure Sizes where
  B : ℕ
  Q : ℕ
  D : ℕ
  F : ℕ
  A : ℕ
  G : ℕ
  J : ℕ
  R : ℕ
  Δ : ℕ
  α : ℕ
  C : ℝ
  V : ℝ
  Z : ℝ
  T : ℝ
  bp : 0 < B
  qp : 0 < Q
  dp : 0 < D
  fp : 0 < F
  ap : 0 < A
  jp : 0 < J
  δp : 0 < Δ
  rp : 1 ≤ R
  vp : 0 ≤ V
  cp : 1 ≤ C
  zp : 1 ≤ Z
  tp : 0 ≤ T
  first : F^2 ≤ A
  mixed : F*J ≤ A
  gain : (F:ℝ)^2*B*Q^2*D^4 ≤ C*J^2

def price (s : Sizes) : ℝ :=
  7168000 * s.V * s.α * s.G * s.T^4 * s.Δ * s.C * s.Z^4 * s.F * s.A^2 * s.J^2

def radius (L : ℝ) (j : ℕ) := L*2^j

structure Shell (s : Sizes) (L : ℝ) (j : ℕ) where
  X : ℕ
  τ : ℕ
  set : Finset Index
  boxes : Blocks
  w : Index → ℕ → Trace.Entry → ℂ
  xp : 1 ≤ X
  tp : 1 ≤ τ
  div : (τ:ℝ) ≤ s.T * radius L j ^ (1/32 : ℝ)
  low : 1 ≤ s.Z * radius L j
  width : (X:ℝ) * s.J ≤ s.Z * radius L j * s.A
  good : Good set boxes s.B s.Q s.D s.F s.A s.G X (ceiling s.B s.Q s.D s.Δ X s.R) τ s.Δ s.α
  wt : ∀ i ∈ set, ∀ q ∈ boxes.qset i, ∀ e ∈ boxes.reps i q,
    ‖w i q e‖ ≤ s.V / (2^j : ℝ)^8 * ((s.J:ℝ)^4 / (s.R:ℝ)^2)

variable {s : Sizes} {L : ℝ} {j : ℕ}

theorem one (d : Shell s L j) (hl : 1 ≤ L) :
    ‖trace d.boxes d.set d.w‖ ≤ price s *
    (((L*2^j) ^ (1/32 : ℝ))^4 * (L * 2^j)^4 / (2^j : ℝ)^8) := by
  have vp := s.vp
  have cp := s.cp
  have zp := s.zp
  have tp := s.tp
  have lp : 0 < L := by linarith
  apply le_trans (weighted d.good s.bp s.qp s.dp s.fp d.xp s.rp s.ap s.δp s.jp d.tp
    (by positivity) s.cp d.low d.wt d.width s.first s.mixed s.gain)
  have t := d.div
  calc
    _ ≤ 7168000 * (s.V/(2^j:ℝ)^8) * s.α * s.G * (s.T * radius L j ^ (1/32 : ℝ))^4 *
        s.Δ * s.C * (s.Z * radius L j)^4 * s.F * s.A^2 * s.J^2 := by
      have : 0 ≤ s.C := by linarith
      gcongr
    _ = _ := by unfold price radius;ring

def geometric (d : ∀ j, Shell s L j) := ∑' j, trace (d j).boxes (d j).set (d j).w

theorem pricePos (s : Sizes) : 0 ≤ price s := by
  have vp := s.vp
  have cp : 0 < s.C := zero_lt_one.trans_le s.cp
  unfold price
  positivity

theorem geometricBound (d : ∀ j, Shell s L j) (hl : 1 ≤ L) :
    Summable (fun j => trace (d j).boxes (d j).set (d j).w) ∧
    ‖geometric d‖ ≤ 8/7 * price s * L^(33/8 : ℝ) := by
  have h := series hl (pricePos s) (fun j => one (d j) hl)
  exact ⟨h.1,h.2.2⟩

/-- Combine any finite collection of modulus windows. Their costs retain
the actual common divisor, Fourier cap, smooth test, height and level. -/
theorem allBlocks {ι : Type} {b : ι → Sizes} (S : Finset ι)
    (d : ∀ i j, Shell (b i) L j) (hl : 1 ≤ L) :
    ‖∑ i ∈ S, geometric (d i)‖ ≤ 8/7 * (∑ i ∈ S, price (b i)) * L^(33/8 : ℝ) := by
  rw [Finset.mul_sum,Finset.sum_mul]
  exact oneSum (fun i _ => (geometricBound (d i) hl).2)

open Finset

/-- A different set of factorisations is allowed at each level. The
Cauchy factor is local. Splitting costs no energy cross terms. -/
theorem split {κ : Type} (D : Finset κ) (z : κ → ℂ) {t : ℝ}
    (card : (D.card:ℝ) ≤ t) :
    ‖∑ k ∈ D, z k‖^2 ≤ t * ∑ k ∈ D, ‖z k‖^2 := by
  have c := sum_mul_sq_le_sq_mul_sq D (fun _ => (1:ℝ)) (fun k => ‖z k‖)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at c
  exact le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le D z) 2)
    (c.trans (mul_le_mul_of_nonneg_right card (by positivity)))

/-- Exceptional energy needed at the second cusp. The vector indexed by
k must use one and the same factorisation in both halves of its square. -/
def energy {ι κ : Type} (E : Finset ι) (D : ι → Finset κ) (z : ι → κ → ℂ)
    (y : ℝ) (r : ι → ℝ) : ℝ := ∑ e ∈ E, y^(2*r e) * ‖∑ k ∈ D e, z e k‖^2

theorem signedComparison {ι κ : Type} {E : Finset ι} {D : ι → Finset κ} {z : ι → κ → ℂ}
    {y t : ℝ} {r a : ι → ℝ}
    (yp : 0 < y)
    (count : ∀ e ∈ E, ((D e).card:ℝ) ≤ t)
    (lower : ∀ e ∈ E, y^(2*r e)/16 ≤ a e) :
    energy E D z y r ≤ 16*t*(∑ e ∈ E, a e * ∑ k ∈ D e, ‖z e k‖^2) := by
  unfold energy
  rw [mul_sum]
  apply sum_le_sum
  intro e he
  have h : y^(2*r e) ≤ 16*a e := by linarith [lower e he]
  calc
    _ ≤ (16*a e)*(t*∑ k ∈ D e, ‖z e k‖^2) :=
      mul_le_mul h (split _ _ (count e he)) (sq_nonneg _) (by linarith [Real.rpow_pos_of_pos yp (2*r e)])
    _ = _ := by ring

/-- Use a same-sign identity and a bound for its regular part. The
identity is stated *before* taking absolute values and for the split
coefficients. A claim about the mixed trace cannot replace it. -/
theorem second {ι κ ι' : Type} {E : Finset ι} {D : ι → Finset κ} {z : ι → κ → ℂ}
    {y t : ℝ} {r a : ι → ℝ}
    {b : ι' → Sizes} {S : Finset ι'} (d : ∀ i j, Shell (b i) L j)
    {err : ℂ} {reg : ℝ} (hl : 1 ≤ L)
    (yp : 0 < y) (tp : 0 ≤ t) (count : ∀ e ∈ E, ((D e).card:ℝ) ≤ t)
    (lower : ∀ e ∈ E, y^(2*r e)/16 ≤ a e)
    (hz : (∑ e ∈ E, a e * ∑ k ∈ D e, ‖z e k‖^2) =
        (∑ i ∈ S, geometric (d i)).re - err.re)
    (he : ‖err‖ ≤ reg) :
    energy E D z y r ≤ (16*t*(8/7*(∑ i ∈ S, price (b i))+reg))* L^(33/8 : ℝ) := by
  have h := signedComparison (z := z) yp count lower
  have h₁ := (Complex.re_le_norm _).trans (allBlocks S d hl)
  have h₂ : -err.re ≤ reg * L^(33/8 : ℝ) := by
    have rp : 0 ≤ reg := (norm_nonneg _).trans he
    exact le_trans (neg_le_abs _) (le_trans (Complex.abs_re_le_norm _)
      (he.trans (le_mul_of_one_le_right rp (Real.one_le_rpow hl (by norm_num)))))
  apply le_trans h
  rw [hz,mul_assoc (16*t),add_mul]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem residual {Y U V r r₀ : ℝ} (y : 0 < Y) (u : 0 < U) (v : 0 < V)
    (p : 0 ≤ r) (m : r ≤ r₀) :
    Y^(2*r) ≤ max 1 (Y^2/(U*V)) ^ r₀ * U^r * V^r := by
  have l := le_max_left (1:ℝ) (Y^2/(U*V))
  have a := Real.rpow_le_rpow (show 0 ≤ Y^2/(U*V) by positivity) (le_max_right 1 _) p
  have e := a.trans (Real.rpow_le_rpow_of_exponent_le l m)
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e
    (Real.rpow_nonneg u.le r)) (Real.rpow_nonneg v.le r))
  rw [Real.div_rpow (by positivity) (by positivity),Real.mul_rpow u.le v.le,
    mul_assoc,div_mul_cancel₀ _ (by positivity),Real.rpow_mul y.le,Real.rpow_two]

/-- Spectral Cauchy inequality. The gain is taken on the second column
only, at the same exceptional parameter on both columns. -/
theorem mixed {ι κ : Type} (E : Finset ι) (D : ι → Finset κ)
    (a w : ι → ℂ) (z : ι → κ → ℂ) (r : ι → ℝ)
    {Y U V K M N : ℝ} (y : 0 < Y) (u : 0 < U) (v : 0 < V)
    (kk : 0 ≤ K) (ml : 0 ≤ M) (nl : 0 ≤ N)
    (rmax : ∀ e ∈ E, 0 ≤ r e ∧ r e ≤ 7/64)
    (bound : ∀ e ∈ E, ‖w e‖ ≤ K*Y^(2*r e))
    (left : ∑ e ∈ E, U^(2*r e)*‖a e‖^2 ≤ M^2)
    (right : energy E D z V r ≤ N^2) :
    ‖∑ e ∈ E, w e * a e * (∑ k ∈ D e, z e k)‖ ≤
      K * max 1 (Y^2/(U*V))^(7/64:ℝ) * M * N := by
  let A e := U^(r e) * ‖a e‖
  let B e := V^(r e) * ‖∑ k ∈ D e, z e k‖
  have eqn (x r : ℝ) (px : 0 < x) (t : ℝ) : (x^r*t)^2 = x^(2*r) * t^2 := by
    rw [mul_pow,mul_comm (2:ℝ) r,Real.rpow_mul px.le,Real.rpow_two]
  have hA : ∑ e ∈ E, A e ^ 2 ≤ M^2 := by
    simpa only [A,eqn U _ u] using (show ∑ e ∈ E, U^(2*r e)*‖a e‖^2 ≤ M^2 from left)
  have hB : ∑ e ∈ E, B e ^ 2 ≤ N^2 := by
    simpa only [B,eqn V _ v,energy] using right
  have cs := (sum_mul_sq_le_sq_mul_sq E A B).trans
    (mul_le_mul hA hB (by positivity) (by positivity))
  have hc : ∑ e ∈ E, A e*B e ≤ M*N :=
    le_of_sq_le_sq (by rwa [mul_pow]) (by positivity)
  rw [mul_assoc _ M N]
  apply le_trans _ (mul_le_mul_of_nonneg_left hc (by positivity))
  rw [mul_sum]
  apply oneSum
  intro e he
  rw [norm_mul,norm_mul]
  have hr := (bound e he).trans (mul_le_mul_of_nonneg_left
    (residual y u v (rmax e he).1 (rmax e he).2) kk)
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hr (norm_nonneg _)) (norm_nonneg _))
  unfold A B
  exact le_of_eq (by ring)

/-- The data for one spectral block after logarithmic inversion. A
positive test has been applied to the second column factorisation by
factorisation. The trace identity, regular estimate, first column and
smooth transform envelopes are inputs here, not axioms of Lean. -/
structure Packet (ι κ β : Type) (Y U V K M N u v : ℝ) where
  E : Finset ι
  D : ι → Finset κ
  S : Finset β
  b : β → Sizes
  rows : ∀ i j, Shell (b i) (window u v) j
  r : ι → ℝ
  a : ι → ℂ
  z : ι → κ → ℂ
  c : ι → ℝ
  w : ι → ℂ
  err : ℂ
  t : ℝ
  reg : ℝ
  tp : 0 ≤ t
  count : ∀ e ∈ E, ((D e).card:ℝ) ≤ t
  rmax : ∀ e ∈ E, 0 ≤ r e ∧ r e ≤ 7/64
  upper : ∀ e ∈ E, ‖w e‖ ≤ (K/(1+|u|)^4/(1+|v|)^4) * Y^(2*r e)
  left : ∑ e ∈ E, U^(2*r e)*‖a e‖^2 ≤ M^2
  lower : ∀ e ∈ E, V^(2*r e)/16 ≤ c e
  identity : (∑ e ∈ E, c e * ∑ k ∈ D e, ‖z e k‖^2) =
    (∑ i ∈ S, geometric (rows i)).re - err.re
  regular : ‖err‖ ≤ reg
  size : 16*t*(8/7*(∑ i ∈ S, price (b i))+reg) ≤ N^2

variable {ι κ β : Type} {Y U V K M N u v : ℝ}

def contribution (p : Packet ι κ β Y U V K M N u v) : ℂ :=
   ∑ e ∈ p.E, p.w e * p.a e * (∑ k ∈ p.D e, p.z e k)

def cost (Y U V K M N : ℝ) := K * max 1 (Y^2/(U*V))^(7/64:ℝ) * M * N

theorem point (p : Packet ι κ β Y U V K M N u v)
    (hy : 0 < Y) (hu : 0 < U) (hv : 0 < V)
    (hk : 0 ≤ K) (hm : 0 ≤ M) (hn : 0 ≤ N) :
    ‖contribution p‖ ≤ cost Y U V K M N *
      (window u v ^ (33/16:ℝ) / (1+|u|)^4 / (1+|v|)^4) := by
  have hl : 1 ≤ window u v := by unfold window;linarith [abs_nonneg u,abs_nonneg v]
  have lp : 0 < window u v := zero_lt_one.trans_le hl
  have h₂ := second p.rows hl hv p.tp p.count p.lower p.identity p.regular
  have hs : energy p.E p.D p.z V p.r ≤ (N * window u v ^ (33/16:ℝ))^2 := by
    rw [mul_pow,← Real.rpow_mul_natCast lp.le,show (33/16:ℝ)*(↑(2:ℕ))=33/8 by norm_num]
    exact h₂.trans (mul_le_mul_of_nonneg_right p.size (by positivity))
  apply le_trans (mixed p.E p.D p.a p.w p.z p.r hy hu hv (by positivity)
    hm (by positivity) p.rmax p.upper p.left hs)
  unfold cost
  exact le_of_eq (by ring)

theorem integrated (p : ∀ u v, Packet ι κ β Y U V K M N u v)
    (hy : 0 < Y) (hu : 0 < U) (hv : 0 < V)
    (hk : 0 ≤ K) (hm : 0 ≤ M) (hn : 0 ≤ N)
    (meas : ∀ u, AEStronglyMeasurable (fun v => contribution (p u v)) volume)
    (meas' : AEStronglyMeasurable (fun u => ∫ v, contribution (p u v)) volume) :
    (∀ u, Integrable (fun v => contribution (p u v))) ∧
    Integrable (fun u => ∫ v, contribution (p u v)) ∧
    ‖∫ u, ∫ v, contribution (p u v)‖ ≤ cost Y U V K M N * (32/15)^2 := by
  have cp : 0 ≤ cost Y U V K M N := by unfold cost;positivity
  exact integrate meas meas' cp (fun u v => point (p u v) hy hu hv hk hm hn)

theorem damp (x : ℝ) : 1 / (1+|x|)^4 ≤ decay x := by
  have p : 1 ≤ 1+|x| := by simp
  have hx := Real.rpow_le_rpow_of_exponent_le p (show (-(↑(4:ℕ)):ℝ) ≤ -(31/16:ℝ) by norm_num)
  rw [Real.rpow_neg (by linarith),Real.rpow_natCast] at hx
  simpa only [one_div,decay] using hx

/-- The outer Fourier integral is after taking the square root, not
before it. One factor (1+|u|)^(-4) has been moved inside the packet.
The remaining terms R0 include regular and zero frequencies. -/
theorem afterRoot (p : ∀ u v, Packet ι κ β Y U V K M N u v)
    (hy : 0 < Y) (hu : 0 < U) (hv : 0 < V)
    (hk : 0 ≤ K) (hm : 0 ≤ M) (hn : 0 ≤ N)
    {H R₀ : ℝ} (hp : 0 ≤ H) (rp : 0 ≤ R₀)
    {f : ℝ → ℂ} (meas : AEStronglyMeasurable f volume)
    (meas' : ∀ u, AEStronglyMeasurable (fun v => contribution (p u v)) volume)
    (sq : ∀ u : ℝ, ‖f u‖^2 ≤ H^2 * (1/(1+|u|)^4) *
        (R₀*(1/(1+|u|)^4) + ‖∫ v, contribution (p u v)‖)) :
    Integrable f ∧ ‖∫ u, f u‖ ≤ H * Real.sqrt (R₀ + cost Y U V K M N * (32/15)) * (32/15) := by
  let P := cost Y U V K M N
  have cp : 0 ≤ P := by unfold P cost;positivity
  have upper (u : ℝ) : ‖f u‖ ≤ H * Real.sqrt (R₀ + P*(32/15)) * decay u := by
    have data : Integrable (fun v => contribution (p u v)) ∧ ‖∫ v, contribution (p u v)‖ ≤ P * decay u * (32/15) := by
      have h (v : ℝ) : ‖contribution (p u v)‖ ≤ P * decay u * decay v := by
        rw [mul_assoc]
        exact (point (p u v) hy hu hv hk hm hn).trans (mul_le_mul_of_nonneg_left (product u v) cp)
      have m := Fourier.finite.const_mul (P * decay u)
      have hf := m.mono' (meas' u) (Filter.Eventually.of_forall h)
      refine ⟨hf,?_⟩
      exact (norm_integral_le_of_norm_le m (Filter.Eventually.of_forall h)).trans_eq
        (by rw [integral_const_mul,integralDecay])
    have inner := data.2
    have du := damp u
    have dz : 0 ≤ decay u := by unfold decay;positivity
    apply le_of_sq_le_sq _ (by positivity)
    apply le_trans (sq u)
    calc
      _ ≤ H^2 * decay u * (R₀*decay u + P*decay u*(32/15)) := by gcongr
      _ = _ := by rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)];ring
  have control := Fourier.finite.const_mul (H * Real.sqrt (R₀ + P*(32/15)))
  have ae := Filter.Eventually.of_forall (f := MeasureTheory.ae (volume : Measure ℝ)) upper
  refine ⟨control.mono' meas ae,(norm_integral_le_of_norm_le control ae).trans_eq ?_⟩
  rw [integral_const_mul,integralDecay]

#print axioms one
#print axioms pricePos
#print axioms geometricBound
#print axioms allBlocks
#print axioms split
#print axioms signedComparison
#print axioms second
#print axioms residual
#print axioms mixed
#print axioms point
#print axioms integrated
#print axioms damp
#print axioms afterRoot
end Gap287.G41.Column
