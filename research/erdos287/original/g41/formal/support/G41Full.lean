import G41Transform
import G41Norm

/-! The entire Poisson frequency grid. Only the exterior indices are
finite at the start. Split each support by the first box containing it. -/
noncomputable section
namespace Gap287.G41.Full
open Real Finset MeasureTheory Column _root_.Gap287.G41.Lattice Trace TraceSum Transform
open scoped FourierTransform Classical
set_option maxHeartbeats 3000000

theorem rearrange {ι : Type} (active : ι → Prop) (tag : ι → ℕ) (f : ι → ℂ) (D : ℕ → Finset ι)
    (eq : ∀ j r, r ∈ D j ↔ active r ∧ j = tag r)
    (b : Summable (fun j => ∑ r ∈ D j, ‖f r‖)) :
    Summable (fun r => if active r then f r else 0) ∧
    Summable (fun j => ∑ r ∈ D j, f r) ∧
    ∑' r, (if active r then f r else 0) = ∑' j, ∑ r ∈ D j, f r := by
  let h : ℕ → ι → ℂ := fun j r => if r ∈ D j then f r else 0
  have b1 : Summable (Function.uncurry h) := by
    apply Summable.of_norm
    rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
    constructor
    · intro j
      exact summable_of_ne_finset_zero (s := D j) (fun r hr => by simp [h,hr])
    · refine b.congr ?_
      intro j
      rw [tsum_eq_sum (s := D j) (fun r hr => by simp [h,hr])]
      exact sum_congr rfl (fun r hr => by simp [h,hr])
  have t (r : ι) : ∑' j, h j r = if active r then f r else 0 := by
    by_cases a : active r
    · simpa only [h,eq,a,true_and,if_true] using (tsum_ite_eq (tag r) (fun _ => f r))
    · simp [h,eq,a]
  have u (j : ℕ) : ∑' r, h j r = ∑ r ∈ D j, f r := by
    rw [tsum_eq_sum (s := D j) (fun r hr => by simp [h,hr])]
    exact sum_congr rfl (fun r hr => by simp [h,hr])
  refine ⟨?_,b1.prod.congr u,?_⟩
  · exact b1.prod_symm.prod.congr t
  · simpa only [t,u] using b1.tsum_comm

variable {L : ℝ} {s : Sizes} {p : Box} {j : ℕ}

def adjust (s : Sizes) (p : Box) (L : ℝ) (j : ℕ) : Box :=
  {p with H := p.b*max p.m p.n*height s L j*s.R, K := height s L j*(p.b*min p.m p.n)}

def packed (e : Entry) := (e.x,e.y,e.z,e.w,e.i,e.j,e.r₁,e.r₂,e.s₁,e.s₂)

theorem packedInj : Function.Injective packed := by
  intro a b e
  cases a;cases b
  simpa only [packed,Prod.mk.injEq,Entry.mk.injEq] using e

theorem legalSet (p : Box) : {r : Raw | Legal p r ∧ Within p (code p r)}.Finite := by
  have ht := (Set.finite_Icc (0:ℕ) p.A).prod <|
    (Set.finite_Icc (0:ℕ) p.A).prod <|
    (Set.finite_Iio ((p.A*p.b)*(p.A*p.b))).prod <|
    (Set.finite_Iio ((p.A*p.b)*(p.A*p.b))).prod <|
    (Set.finite_Iio p.m).prod <| (Set.finite_Iio p.n).prod <|
    (Set.finite_Icc (-(p.H:ℤ)) (p.H:ℤ)).prod <| (Set.finite_Icc (-(p.H:ℤ)) (p.H:ℤ)).prod <|
    (Set.finite_Icc (-(p.H:ℤ)) (p.H:ℤ)).prod (Set.finite_Icc (-(p.H:ℤ)) (p.H:ℤ))
  apply Set.Finite.of_injOn (f := fun r => packed (code p r)) _ _ ht
  · intro r hr
    obtain ⟨a,b⟩ := hr
    have h : level r.x r.y p.b ≤ p.A*p.b*(p.A*p.b) :=
      (Nat.lcm_le_mul (mul_pos a.x.1 p.bp) (mul_pos a.y.1 p.bp)).trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ a.x.2)
        (Nat.mul_le_mul_right _ a.y.2))
    have within {u : ℤ} (c : u.natAbs ≤ p.H) : u ∈ Set.Icc (-(p.H:ℤ)) (p.H:ℤ) :=
      ⟨by omega,by omega⟩
    exact ⟨⟨Nat.zero_le _,a.x.2⟩,⟨Nat.zero_le _,a.y.2⟩,a.z.trans_le h,a.w.trans_le h,a.i,a.j,
      within b.1.1,within b.2.1.1,within b.1.2,within b.2.1.2⟩
  · intro r hr t hq e
    exact injective p ⟨hr.1.x.1,hr.1.y.1⟩ ⟨hq.1.x.1,hq.1.y.1⟩ (packedInj e)

theorem eventuallyInside (s : Sizes) (p : Box) (h : 1 ≤ L) (e : Entry) :
    ∃ j, Inside s p L j e := by
  let n := e.r₁.natAbs + e.s₁.natAbs + e.r₂.natAbs + e.s₂.natAbs +
    (e.r₂-e.r₁).natAbs + (e.s₂-e.s₁).natAbs
  have b : 1 ≤ s.Z := s.zp
  have a : (s.J:ℝ) ≤ s.A := by
    exact_mod_cast (show s.J ≤ s.A from (by simpa using Nat.mul_le_mul_right s.J s.fp :
      s.J ≤ s.F*s.J).trans s.mixed)
  have jp : (0:ℝ) < s.J := by exact_mod_cast s.jp
  have u : (n:ℝ) ≤ (2:ℝ)^n := by exact_mod_cast Nat.lt_two_pow_self.le
  have l : n ≤ height s L n := by
    apply Nat.le_floor
    rw [le_div_iff₀ jp]
    unfold radius
    exact mul_le_mul (u.trans ((le_mul_of_one_le_left (by positivity) h).trans
        (le_mul_of_one_le_left (by positivity) b))) a jp.le (by positivity)
  have bp := p.bp
  have mp := p.mp
  have np := p.np
  have hp : n ≤ p.b*max p.m p.n*height s L n*s.R := by
    calc
      n = 1*n*1 := by simp
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (mul_pos bp (mp.trans_le (le_max_left ..))) l) s.rp
  have kp : n ≤ height s L n*(p.b*min p.m p.n) := by
    simpa only [mul_one] using Nat.mul_le_mul l
      (show 1 ≤ p.b*min p.m p.n from mul_pos bp (lt_min mp np))
  refine ⟨n,?_⟩
  unfold Inside
  dsimp only
  unfold n at hp kp ⊢
  omega

def first (s : Sizes) (p : Box) (h : 1 ≤ L) (e : Entry) :=
  Nat.find (eventuallyInside s p h e)

theorem legal (s : Sizes) (L : ℝ) (j : ℕ) {r : Raw} (a : Legal p r) :
    Legal (adjust s p L j) r :=
  ⟨a.x,a.y,a.z,a.w,a.inv,a.i,a.j,a.left,a.right,a.small⟩

structure Frame (s : Sizes) (L : ℝ) where
  set : Finset Index
  qs : Index → Finset ℕ
  b : Index → ℕ → Box
  use : Index → ℕ → Raw → Prop
  amp : Index → ℕ → Raw → Space → ℂ
  hl : 1 ≤ L
  guard : 128 ≤ s.Z
  upper : ∀ i ∈ set, admissible s.B s.Q s.D s.F i
  inner : ∀ i ∈ set, ∀ q ∈ qs i, q ∈ interval s.Q
  fixed : ∀ i ∈ set, ∀ q ∈ qs i, let p := b i q
    p.A = 2*s.A ∧ p.b = s.Δ*i.b ∧ p.m = s.Δ*q*i.d₁*i.d₂ ∧
    p.n = s.Δ*i.q'*i.d₃*i.d₄ ∧ p.r.natAbs = s.Δ*q*(s.α*i.t) ∧
    p.s.natAbs = s.Δ*i.q'*(s.α*i.t')
  live : ∀ i q r, use i q r → Legal (b i q) r ∧ s.A^2*(r.x.gcd r.y) ≤ r.x*r.y*s.G
  smooth : ∀ i q r, use i q r → Smooth L s.V (amp i q r)

variable (d : Frame s L)

def Frame.tag (i : Index) (q : ℕ) (r : Raw) :=
  first s (d.b i q) d.hl (code (d.b i q) r)

def Frame.boxes (j : ℕ) (i : Index) (q : ℕ) := adjust s (d.b i q) L j

theorem Frame.finite (j : ℕ) (i : Index) (q : ℕ) :
    {r : Raw | d.use i q r ∧ j = d.tag i q r}.Finite := by
  apply (legalSet (d.boxes j i q)).subset
  intro r h
  obtain ⟨on,e⟩ := h
  subst j
  exact ⟨legal s L _ (d.live _ _ _ on).1,
    Nat.find_spec (eventuallyInside s (d.b i q) d.hl (code (d.b i q) r))⟩

def Frame.points (j : ℕ) (i : Index) (q : ℕ) := (d.finite j i q).toFinset

theorem Frame.mem (i : Index) (q j : ℕ) (r : Raw) :
    r ∈ d.points j i q ↔ d.use i q r ∧ j = d.tag i q r :=
  Set.Finite.mem_toFinset _

def Frame.physical (j : ℕ) : Physical s L j where
  set := d.set
  qs := d.qs
  boxes := d.boxes j
  upper := d.upper
  inner := d.inner
  fixed := by
    intro i hi q hq
    obtain ⟨a,b,m,n,r,t⟩ := d.fixed i hi q hq
    exact ⟨a,b,m,n,r,t,rfl,rfl⟩
  points := d.points j
  amp := d.amp
  guards := by
    intro i _ q _ r hr
    obtain ⟨a,e⟩ := (d.mem i q j r).mp hr
    obtain ⟨leg,u⟩ := d.live i q r a
    subst j
    have h := eventuallyInside s (d.b i q) d.hl (code (d.b i q) r)
    refine ⟨legal s L _ leg,Nat.find_spec h,?_,u⟩
    intro t ht
    exact Nat.find_min h (show t < d.tag i q r by omega)
  smooth := fun i _ q _ r hr => d.smooth i q r ((d.mem i q j r).mp hr).1

def Frame.band (j : ℕ) := (d.physical j).band d.hl d.guard

def Frame.term (i : Index) (q : ℕ) (r : Raw) : ℂ :=
  let p := d.b i q
  let e := code p r
  𝓕 (d.amp i q r) (omega4 s p e) * jacobian s / (den p e:ℂ)

def Frame.value : ℂ :=
  ∑ i ∈ d.set, ∑ q ∈ d.qs i, ∑' r, (if d.use i q r then d.term i q r else 0)

def Frame.signed (i : Index) (q j : ℕ) := ∑ r ∈ d.points j i q, d.term i q r
def Frame.cap (i : Index) (q j : ℕ) := ∑ r ∈ d.points j i q, ‖d.term i q r‖

variable {k : ℕ} {x : ℝ}
theorem Frame.account (g : Scale s k x) :
    Summable (fun j => ∑ i ∈ d.set, ∑ q ∈ d.qs i, d.cap i q j) :=
  (complete g d.hl d.guard d.physical).1

theorem Frame.each (g : Scale s k x) {i : Index} (hi : i ∈ d.set) {q : ℕ} (hq : q ∈ d.qs i) :
    Summable (d.cap i q) := by
  have pos (i q j) : 0 ≤ d.cap i q j := by unfold Frame.cap;positivity
  apply Summable.of_nonneg_of_le (pos i q) _ (d.account g)
  intro j
  exact le_trans (single_le_sum (f := fun q => d.cap i q j) (fun _ _ => pos ..) hq)
    (single_le_sum (f := fun i => ∑ q ∈ d.qs i, d.cap i q j)
      (fun _ _ => sum_nonneg (fun _ _ => pos ..)) hi)

theorem Frame.arrange (g : Scale s k x) {i : Index} (hi : i ∈ d.set) {q : ℕ} (hq : q ∈ d.qs i) :
    Summable (fun r => if d.use i q r then d.term i q r else 0) ∧
    Summable (d.signed i q) ∧
    ∑' r, (if d.use i q r then d.term i q r else 0) = ∑' j, d.signed i q j :=
  rearrange (d.use i q) (d.tag i q) (d.term i q) (fun j => d.points j i q)
    (d.mem i q) (d.each g hi hq)

def Frame.shells (g : Scale s k x) (j : ℕ) := (d.band j).shell g d.hl

theorem Frame.expansion (g : Scale s k x) :
    d.value = geometric (d.shells g) := by
  have u (i : Index) (hi : i ∈ d.set) (q) (hq : q ∈ d.qs i) :
      Summable (d.signed i q) := (d.arrange g hi hq).2.1
  have r (i : Index) (hi : i ∈ d.set) :
      Summable (fun j => ∑ q ∈ d.qs i, d.signed i q j) := summable_sum (u i hi)
  have e (j : ℕ) : trace (d.shells g j).boxes (d.shells g j).set (d.shells g j).w =
      ∑ i ∈ d.set, ∑ q ∈ d.qs i, d.signed i q j := (d.band j).equality.symm
  unfold geometric Frame.value
  simp only [e]
  rw [Summable.tsum_finsetSum r]
  apply sum_congr rfl
  intro i hi
  rw [Summable.tsum_finsetSum (u i hi)]
  exact sum_congr rfl (fun q hq => (d.arrange g hi hq).2.2)

theorem Frame.bound (g : Scale s k x) :
    ‖d.value‖ ≤ 8/7*Column.price s*L^(33/8 : ℝ) := by
  rw [d.expansion g]
  exact (geometricBound (d.shells g) d.hl).2

/-- An actual split same-cusp identity can be used before summing
over the integral Poisson translates. Lower bounds are on the signed
test. The regular part is charged separately. -/
theorem comparison {ι κ σ : Type} {E : Finset ι} {D : ι → Finset κ}
    {z : ι → κ → ℂ} {y t : ℝ} {r a : ι → ℝ}
    {b : σ → Sizes} {S : Finset σ}
    (u : ∀ i, Frame (b i) L) (v : ∀ i, Scale (b i) k x)
    {err : ℂ} {reg : ℝ} (hl : 1 ≤ L)
    (yp : 0 < y) (tp : 0 ≤ t) (count : ∀ e ∈ E, ((D e).card:ℝ) ≤ t)
    (lower : ∀ e ∈ E, y^(2*r e)/16 ≤ a e)
    (hz : (∑ e ∈ E, a e * ∑ l ∈ D e, ‖z e l‖^2) =
      (∑ i ∈ S, (u i).value).re - err.re)
    (he : ‖err‖ ≤ reg) :
    energy E D z y r ≤ (16*t*(8/7*(∑ i ∈ S, Column.price (b i))+reg))* L^(33/8 : ℝ) := by
  have q (i) := (u i).expansion (v i)
  simp only [q] at hz
  exact Column.second (fun i => (u i).shells (v i)) hl yp tp count lower hz he

#print axioms rearrange
#print axioms packedInj
#print axioms legalSet
#print axioms eventuallyInside
#print axioms legal
#print axioms Frame.finite
#print axioms Frame.mem
#print axioms Frame.account
#print axioms Frame.each
#print axioms Frame.arrange
#print axioms Frame.expansion
#print axioms Frame.bound
#print axioms comparison
end Gap287.G41.Full
