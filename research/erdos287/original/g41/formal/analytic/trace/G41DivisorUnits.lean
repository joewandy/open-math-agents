import G41Modular
import G41TraceSum

noncomputable section G41LiftUnit

/-! The reduced trace uses a single unit and its inverse. Recover a unit
class from the two rows together, with no coprimality on their signed
numerators. The rotation uniqueness proof stays in G41Modular. -/
namespace Gap287.G41.Lift
open Finset Trace
set_option maxHeartbeats 1400000

variable {p : Box} {e e' : Entry} {z z' w w' m : ℕ} {β : ℤ}

private theorem invert (hz : z*w ≡ 1 [MOD m]) (hz' : z'*w' ≡ 1 [MOD m])
    (e : β*(w:ℤ) ≡ β*(w':ℤ) [ZMOD (m:ℤ)]) :
    β*(z:ℤ) ≡ β*(z':ℤ) [ZMOD (m:ℤ)] := by
  have t : (z:ℤ)*w ≡ 1 [ZMOD (m:ℤ)] := by exact_mod_cast hz
  have t' : (z':ℤ)*w' ≡ 1 [ZMOD (m:ℤ)] := by exact_mod_cast hz'
  calc
    β*(z:ℤ) = β*z*1 := by ring
    _ ≡ β*z*(z'*w') [ZMOD (m:ℤ)] := (t'.mul_left _).symm
    _ = β*w'*((z:ℤ)*z') := by ring
    _ ≡ β*w*((z:ℤ)*z') [ZMOD (m:ℤ)] := e.symm.mul_right _
    _ = β*z'*(z*w) := by ring
    _ ≡ β*z'*1 [ZMOD (m:ℤ)] := t.mul_left _
    _ = β*z' := by ring

private theorem gcd_recover {c d : ℤ}
    (h : c*z ≡ c*z' [ZMOD (m:ℤ)]) (k : d*z ≡ d*z' [ZMOD (m:ℤ)]) :
    c.natAbs.gcd d.natAbs * z ≡ c.natAbs.gcd d.natAbs * z' [MOD m] := by
  rw [Int.modEq_iff_dvd,← mul_sub,← Int.natAbs_dvd_natAbs,
    Int.natAbs_natCast,Int.natAbs_mul] at h k
  rw [Nat.modEq_iff_dvd,Int.natCast_mul,Int.natCast_mul,← mul_sub,
    ← Int.natAbs_dvd_natAbs,Int.natAbs_natCast,Int.natAbs_mul,Int.natAbs_natCast]
  rw [← Nat.gcd_mul_right]
  exact Nat.dvd_gcd h k

/-- For a fixed pair of factors, both frequencies constrain the same
unit modulo the least common multiple of their reduced moduli. -/
theorem joint {r s : ℤ} (mp : 0 < m) (u : z*w ≡ 1 [MOD m]) (v : z'*w' ≡ 1 [MOD m])
    (left : r*z ≡ r*z' [ZMOD (m:ℤ)]) (right : s*w ≡ s*w' [ZMOD (m:ℤ)]) :
    z ≡ z' [MOD m / m.gcd (r.natAbs.gcd s.natAbs)] :=
  Nat.ModEq.cancel_left_div_gcd mp (gcd_recover left (invert u v right))

theorem sameSide {x y b i i' : ℕ} {r t : ℤ}
    (h : Side m x y b β z i r t) (h' : Side m x y b β z' i' r t) :
    β*z ≡ β*z' [ZMOD level x y b] := by
  have g := phase h
  have g' := phase h'
  have both := Int.modEq_and_modEq_iff_modEq_lcm.mp
    (And.intro (g.1.symm.trans g'.1) (g.2.1.symm.trans g'.2.1))
  simpa only [Int.lcm_def,Int.natAbs_natCast,level] using both

def lifts (p : Box) (e : Entry) :=
  (level e.x e.y p.b).gcd (p.r.natAbs.gcd p.s.natAbs)
def digit (p : Box) (e : Entry) := e.z / (level e.x e.y p.b / lifts p e)

theorem digitBound (h : Fits p e) : digit p e < lifts p e := by
  have lp : 0 < level e.x e.y p.b := Nat.zero_lt_of_lt h.zl
  have dv : lifts p e ∣ level e.x e.y p.b := Nat.gcd_dvd_left ..
  have hp : 0 < lifts p e := Nat.gcd_pos_of_pos_left _ lp
  apply (Nat.div_lt_iff_lt_mul (Nat.div_pos (Nat.le_of_dvd lp dv) hp)).mpr
  rw [mul_comm,Nat.div_mul_cancel dv]
  exact h.zl

/-- The two factor choices, all four representatives and a single
joint lift digit determine the unit, its inverse and both rotations. -/
theorem unique (h : Fits p e) (h' : Fits p e')
    (x0 : e.x = e'.x) (y0 : e.y = e'.y)
    (fr : e.r₁ = e'.r₁) (fs : e.s₁ = e'.s₁)
    (gr : e.r₂ = e'.r₂) (gs : e.s₂ = e'.s₂)
    (b0 : digit p e = digit p e') : e = e' := by
  rcases e with ⟨x,y,z,w,i,j,r,t,s,v⟩
  rcases e' with ⟨x',y',z',w',i',j',r',t',s',v'⟩
  dsimp only at x0 y0 fr fs gr gs
  subst x' y' r' s' t' v'
  let d := level x y p.b / (level x y p.b).gcd (p.r.natAbs.gcd p.s.natAbs)
  have zz : z % d = z' % d :=
    joint (Nat.zero_lt_of_lt h.zl) h.inv h'.inv (sameSide h.first h'.first)
      (sameSide h.second h'.second)
  have eq : z = z' := by
    have a := Nat.mod_add_div z d
    rwa [zz,show z / d = z' / d from b0,Nat.mod_add_div,eq_comm] at a
  subst z'
  exact uniqueEntry h h' rfl rfl rfl rfl rfl rfl rfl

/-- Sharp bound with the two factors and four signed representatives
fixed. A finite subset need not contain all valid lifts. -/
theorem jointCard {V : Finset Entry} {x y : ℕ} {l r : Pair}
    (h : ∀ e ∈ V, Fits p e)
    (fx : ∀ e ∈ V, e.x = x) (fy : ∀ e ∈ V, e.y = y)
    (fl : ∀ e ∈ V, L e = l) (fr : ∀ e ∈ V, R e = r) :
    V.card ≤ (level x y p.b).gcd (p.r.natAbs.gcd p.s.natAbs) := by
  rw [← card_range ((level x y p.b).gcd (p.r.natAbs.gcd p.s.natAbs))]
  apply card_le_card_of_injOn (digit p)
  · intro e he
    have f := digitBound (h e he)
    rw [lifts,fx e he,fy e he] at f
    exact mem_range.mpr f
  · intro e he e' he' eq
    have h1 := Prod.mk.inj ((fl _ he).trans (fl _ he').symm)
    have h2 := Prod.mk.inj ((fr _ he).trans (fr _ he').symm)
    exact unique (h _ he) (h _ he') ((fx _ he).trans (fx _ he').symm)
      ((fy _ he).trans (fy _ he').symm) h1.1 h1.2 h2.1 h2.2 eq

end Gap287.G41.Lift
end G41LiftUnit

noncomputable section G41LiftCount

/-! Reuse the four product sectors of G41Modular. Their two terminal
counting arguments are adapted from Trace.fixed and Trace.traceCount to
use the digit supplied by both signed numerators. -/
namespace Gap287.G41.Lift
open Finset Trace
set_option maxHeartbeats 2000000

variable {p : Box} {τ G : ℕ} {V : Finset Entry}

theorem fixedJoint {l r : Pair} (bd : Budget p τ)
    (h : ∀ e ∈ V, Fits p e) (g : ∀ e ∈ V, lifts p e ≤ G)
    (fl : ∀ e ∈ V, L e = l) (fr : ∀ e ∈ V, R e = r) :
    V.card ≤ price p τ l * (price p τ r * G) := by
  have xc : (V.image Entry.x).card ≤ price p τ l :=
    coordinate bd fun e he => (fl e he) ▸ leftFacts (h e he)
  have yc : (V.image Entry.y).card ≤ price p τ r :=
    coordinate bd fun e he => (fr e he) ▸ rightFacts (h e he)
  refine le_trans ?_ (Nat.mul_le_mul xc (Nat.mul_le_mul_right G yc))
  rw [← card_range G, ← card_product, ← card_product]
  apply card_le_card_of_injOn (fun e => (e.x,e.y,digit p e))
  · intro e he
    exact mem_product.mpr ⟨mem_image_of_mem _ he,mem_product.mpr
      ⟨mem_image_of_mem _ he,mem_range.mpr (lt_of_lt_of_le (digitBound (h _ he)) (g _ he))⟩⟩
  · intro e he e' he' eq
    have key := Prod.mk.inj eq
    have key' := Prod.mk.inj key.2
    have h1 := Prod.mk.inj ((fl _ he).trans (fl _ he').symm)
    have h2 := Prod.mk.inj ((fr _ he).trans (fr _ he').symm)
    exact unique (h _ he) (h _ he') key.1 key'.1 h1.1 h1.2 h2.1 h2.2 key'.2

theorem traceJoint (bd : Budget p τ)
    (h : ∀ e ∈ V, Fits p e) (g : ∀ e ∈ V, lifts p e ≤ G) :
    V.card ≤ cost p τ G := by
  have finish (l r : Pair) (W : Finset Entry) (hw : W ⊆ V)
      (fl : ∀ e ∈ W, L e = l) (fr : ∀ e ∈ W, R e = r)
      (a b : ℕ) (ha : ∀ e ∈ W, price p τ (L e) = a)
      (hb : ∀ e ∈ W, price p τ (R e) = b) :
      W.card ≤ a * (b * G) := by
    rcases W.eq_empty_or_nonempty with h0 | ⟨e,he⟩
    · simp [h0]
    rw [← ha e he,← hb e he,fl e he,fr e he]
    exact fixedJoint bd (fun u hu => h _ (hw hu)) (fun u hu => g _ (hw hu)) fl fr
  unfold cost
  apply separate (fun e => val (L e) = goal p)
  · intro W hw exl
    apply separate (fun e => val (R e) = goal p)
    · intro U hu exr
      have sub := Subset.trans hu hw
      apply twice (f := L) (g := R) (exactCount bd
        (fun _ he => leftFacts (h _ (sub he))) (fun _ he => exl _ (hu he)))
      · intro _ S hs _
        exact exactCount bd (fun _ he => rightFacts (h _ (sub (hs he))))
          (fun _ he => exr _ (hs he))
      · intro l r S hs fl fr
        exact finish l r S (Subset.trans hs sub) fl fr _ _
          (fun _ he => ite_eq_left (exl _ (hu (hs he)))) (fun _ he => ite_eq_left (exr _ (hs he)))
    · intro U hu nexr
      have sub := Subset.trans hu hw
      apply twice (f := L) (g := R) (exactCount bd
        (fun _ he => leftFacts (h _ (sub he))) (fun _ he => exl _ (hu he)))
      · intro l S hs fl
        exact nearby (l := l) fun e he => (fl e he) ▸ forward (h _ (sub (hs he)))
      · intro l r S hs fl fr
        exact finish l r S (Subset.trans hs sub) fl fr _ _
          (fun _ he => ite_eq_left (exl _ (hu (hs he)))) (fun _ he => ite_eq_right (nexr _ (hs he)))
  · intro W hw nexl
    apply separate (fun e => val (R e) = goal p)
    · intro U hu exr
      have sub := Subset.trans hu hw
      apply twice (f := R) (g := L) (exactCount bd
        (fun _ he => rightFacts (h _ (sub he))) exr)
      · intro r S hs fr
        exact nearby (l := r) fun e he => (fr e he) ▸ backward (h _ (sub (hs he)))
      · intro r l S hs fr fl
        exact finish l r S (Subset.trans hs sub) fl fr _ _
          (fun _ he => ite_eq_right (nexl _ (hu (hs he)))) (fun _ he => ite_eq_left (exr _ (hs he)))
    · intro U hu nexr
      have sub := Subset.trans hu hw
      have pick := fun e (he : e ∈ U) => leftFacts (h _ (sub he))
      apply twice (f := L) (g := R) (pairCount bd pick (productImage pick))
      · intro l S hs fl
        exact nearby (l := l) fun e he => (fl e he) ▸ forward (h _ (sub (hs he)))
      · intro l r S hs fl fr
        exact finish l r S (Subset.trans hs sub) fl fr _ _
          (fun _ he => ite_eq_right (nexl _ (hu (hs he)))) (fun _ he => ite_eq_right (nexr _ (hs he)))

/-- Remove all level dependence from the lift factor. No assumption
on either q's coprimality is used in this reduction. -/
theorem jointCount (bd : Budget p τ) (h : ∀ e ∈ V, Fits p e) :
    V.card ≤ scale τ p.A (width p) (offsets p) * p.r.natAbs.gcd p.s.natAbs := by
  rw [← collect]
  apply traceJoint bd h
  intro e _
  exact Nat.gcd_le_right _ (Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr p.rn))

end Gap287.G41.Lift
end G41LiftCount

noncomputable section G41LiftGcd

/-! Average the gcd over arbitrary windows. The q-window may depend
on t. Both signs of either difference variable are permitted. -/
namespace Gap287.G41.Lift
open Finset Trace
set_option maxHeartbeats 1800000

variable {n Q F Q' F' θ : ℕ}

/-- Splitting the second argument costs no coprimality hypothesis. -/
theorem gcdProduct (hn : 0 < n) (x y : ℕ) :
    n.gcd (x*y) ≤ n.gcd x * n.gcd y :=
  Nat.le_of_dvd
    (Nat.mul_pos (Nat.gcd_pos_of_pos_left x hn) (Nat.gcd_pos_of_pos_left y hn))
    (Nat.gcd_mul_right_dvd_mul_gcd n x y)

/-- For fixed n, apply the elementary divisor sum to q and t separately.
The n used in the trace is the other copy's q' times its |t'|. -/
theorem average {ι : Type} {I : Finset ι} {T : ι → ℕ} {qs : ι → Finset ℕ}
    (hn : 0 < n) (ht : ∀ i ∈ I, 0 < T i ∧ T i ≤ F)
    (inj : Set.InjOn T ↑I) (hq : ∀ i ∈ I, ∀ q ∈ qs i, 0 < q ∧ q ≤ Q) :
    ∑ i ∈ I, ∑ q ∈ qs i, n.gcd (q * T i) ≤ n.divisors.card^2 * Q * F := by
  have a : ∑ i ∈ I, n.gcd (T i) ≤ n.divisors.card * F := by
    rw [← sum_image (f := n.gcd) inj]
    apply gcdSum hn
    intro t he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    exact ht i hi
  calc
    _ ≤ ∑ i ∈ I, (n.divisors.card * Q) * n.gcd (T i) := by
      apply sum_le_sum
      intro i hi
      apply le_trans (sum_le_sum (fun q _ => gcdProduct hn q (T i)))
      rw [← sum_mul]
      exact Nat.mul_le_mul_right _ (gcdSum hn (hq i hi))
    _ ≤ n.divisors.card * Q * (n.divisors.card * F) := by
      rw [← mul_sum]
      exact Nat.mul_le_mul_left _ a
    _ = _ := by ring

/-- Signed version with the signs included in the domain. -/
theorem signedAverage {I : Finset ℤ} {qs : ℤ → Finset ℕ}
    (hn : 0 < n) (ht : ∀ t ∈ I, t ≠ 0 ∧ t.natAbs ≤ F)
    (hq : ∀ t ∈ I, ∀ q ∈ qs t, 0 < q ∧ q ≤ Q) :
    ∑ t ∈ I, ∑ q ∈ qs t, n.gcd (q * t.natAbs) ≤ 2 * n.divisors.card^2 * Q * F := by
  have t0 (t : ℤ) (ht' : t ∈ I) : 0 < t.natAbs ∧ t.natAbs ≤ F :=
    ⟨Int.natAbs_pos.mpr (ht t ht').1,(ht t ht').2⟩
  rw [← sum_filter_add_sum_filter_not I (fun t => 0 < t),
    show 2*n.divisors.card^2*Q*F = n.divisors.card^2*Q*F+n.divisors.card^2*Q*F by ring]
  apply Nat.add_le_add
  · apply average hn (fun t h => t0 t (mem_filter.mp h).1) _ (fun t h => hq t (mem_filter.mp h).1)
    intro u hu v hv e
    have a := (mem_filter.mp hu).2
    have b := (mem_filter.mp hv).2
    omega
  · apply average hn (fun t h => t0 t (mem_filter.mp h).1) _ (fun t h => hq t (mem_filter.mp h).1)
    intro u hu v hv e
    have a := (mem_filter.mp hu).2
    have b := (mem_filter.mp hv).2
    omega

/-- Full signed double average. It suffices to control divisor counts
of the second copy's q'|t'|. The first copy may depend on both of them. -/
theorem signedDouble {J : Finset ℤ} {ps : ℤ → Finset ℕ}
    {I : ℤ → ℕ → Finset ℤ} {qs : ℤ → ℕ → ℤ → Finset ℕ}
    (ht' : ∀ v ∈ J, v ≠ 0 ∧ v.natAbs ≤ F')
    (hp : ∀ v ∈ J, ∀ p ∈ ps v, 0 < p ∧ p ≤ Q' ∧ (p * v.natAbs).divisors.card ≤ θ)
    (ht : ∀ v ∈ J, ∀ p ∈ ps v, ∀ t ∈ I v p, t ≠ 0 ∧ t.natAbs ≤ F)
    (hq : ∀ v ∈ J, ∀ p ∈ ps v, ∀ t ∈ I v p, ∀ q ∈ qs v p t, 0 < q ∧ q ≤ Q) :
    ∑ v ∈ J, ∑ p ∈ ps v, ∑ t ∈ I v p, ∑ q ∈ qs v p t,
      (p * v.natAbs).gcd (q * t.natAbs) ≤ 4 * θ^2 * Q * F * Q' * F' := by
  have jc : J.card ≤ 2*F' := by
    let m := Icc (1:ℕ) F'
    have sub : J ⊆ m.image (fun x : ℕ => (x:ℤ)) ∪ m.image (fun x : ℕ => -(x:ℤ)) := by
      intro v hv
      have z := ht' v hv
      have inc : v.natAbs ∈ m := mem_Icc.mpr ⟨Int.natAbs_pos.mpr z.1,z.2⟩
      rcases le_or_gt 0 v with h | h
      · exact mem_union.mpr (.inl (mem_image.mpr ⟨_,inc,by omega⟩))
      · exact mem_union.mpr (.inr (mem_image.mpr ⟨_,inc,by omega⟩))
    have c := le_trans (card_le_card sub) (le_trans (card_union_le ..)
      (Nat.add_le_add card_image_le card_image_le))
    simpa [m,two_mul] using c
  have pc (v : ℤ) (hv : v ∈ J) : (ps v).card ≤ Q' := by
    have s : ps v ⊆ Icc 1 Q' := fun p h => mem_Icc.mpr
      ⟨(hp v hv p h).1,(hp v hv p h).2.1⟩
    simpa using card_le_card s
  calc
    _ ≤ ∑ _ ∈ J, Q' * (2 * θ^2 * Q * F) := by
      apply sum_le_sum
      intro v hv
      apply le_trans _ (Nat.mul_le_mul_right _ (pc v hv))
      rw [← Nat.cast_id (ps v).card,← nsmul_eq_mul,← sum_const]
      apply sum_le_sum
      intro p h
      obtain ⟨pos,_,cap⟩ := hp v hv p h
      apply le_trans (signedAverage (Nat.mul_pos pos (Int.natAbs_pos.mpr (ht' v hv).1))
        (ht v hv p h) (hq v hv p h))
      gcongr
    _ ≤ 2*F' * (Q' * (2 * θ^2 * Q * F)) := by
      rw [sum_const,nsmul_eq_mul,Nat.cast_id]
      exact Nat.mul_le_mul_right _ jc
    _ = _ := by ring

end Gap287.G41.Lift
end G41LiftGcd

noncomputable section G41TraceProduct

/-! Group by the product of the stripped auxiliary factors.
A pair can have severely unequal factors. The rotation modulus
and every denominator only use their product. The second slot
is the singleton {1}. This leaves the count (2D)^4 unchanged.
The splitting cost is charged at the coefficient table. -/
namespace Gap287.G41.TraceSum
open Finset Trace
set_option maxHeartbeats 2800000

def paired (B Q D F : ℕ) (i : Index) :=
  i.b ∈ interval B ∧ i.q' ∈ interval Q ∧
  i.d₁ ∈ Icc (D^2) (4*D^2) ∧ i.d₂ ∈ Icc 1 1 ∧
  i.d₃ ∈ Icc (D^2) (4*D^2) ∧ i.d₄ ∈ Icc 1 1 ∧
  i.t ∈ interval F ∧ i.t' ∈ interval F

variable {B Q D F A J R G X Y τ Δ α : ℕ} {S : Finset Index}

structure Joint (s : Finset Index) (u : Blocks) (B Q D F A G X Y τ Δ α : ℕ) : Prop where
  outer : ∀ i ∈ s, paired B Q D F i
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

variable {u : Blocks}

theorem jointPay (h : Joint S u B Q D F A G X Y τ Δ α)
    {i : Index} (hi : i ∈ S) {q : ℕ} (hq : q ∈ u.qset i)
    {e : Entry} (he : e ∈ u.reps i q) :
    (Δ*Q*D^2)^2 * (A^2*(Δ*B)) ≤ den (u.box i q) e * G := by
  have chk := h.outer i hi
  simp only [TraceSum.paired,interval,mem_Icc] at chk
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
    _ = (Δ*Q*D^2*1)*(Δ*Q*D^2*1)*(A*A*(Δ*B)) := by ring
    _ ≤ (Δ*q*i.d₁*i.d₂)*(Δ*i.q'*i.d₃*i.d₄)*(A^2*(Δ*i.b)) := by rw [sq A];gcongr
    _ ≤ _ := Nat.mul_le_mul_left _ hl

theorem jointCaps {i : Index} {q : ℕ} {p : Box}
    (i0 : paired B Q D F i) (q0 : q ∈ interval Q)
    (hb : p.b = Δ*i.b) (hm : p.m = Δ*q*i.d₁*i.d₂) (hn : p.n = Δ*i.q'*i.d₃*i.d₄)
    (freq : p.H ≤ p.b * max p.m p.n * X * R) :
    p.H*p.H ≤ ceiling B Q D Δ X R * p.b := by
  simp only [TraceSum.paired,interval,mem_Icc] at i0 q0
  obtain ⟨⟨_,b⟩,⟨_,q'⟩,⟨_,x⟩,⟨_,y⟩,⟨_,z⟩,⟨_,t⟩,_⟩ := i0
  apply widthCap _ _ _ freq
  · rw [hb,mul_comm 2 Δ,mul_assoc]
    gcongr
  · rw [hm,show 8*Δ*Q*D^2 = Δ*(2*Q)*(4*D^2)*1 by ring]
    gcongr
    exact q0.2
  · rw [hn,show 8*Δ*Q*D^2 = Δ*(2*Q)*(4*D^2)*1 by ring]
    gcongr

end Gap287.G41.TraceSum
end G41TraceProduct

noncomputable section G41LiftTotal

/-! Joint lift count on the actual reduced trace. An Index already
records absolute values in one choice of signs. Retain every factor and
both t windows. The new divisor allowance θ concerns only q' t'. -/
namespace Gap287.G41.Lift
open Finset Trace TraceSum
open scoped Classical
set_option maxHeartbeats 2500000

variable {B Q D F A J R G X Y τ θ Δ α : ℕ} {S : Finset Index} {u : Blocks}

/-- The additional identity used beyond TraceSum.Good. Box.r and
Box.s can have either sign, independently and even varying by index. -/
def Second (S : Finset Index) (u : Blocks) (Δ α : ℕ) : Prop :=
  ∀ i ∈ S, ∀ q ∈ u.qset i, (u.box i q).s.natAbs = Δ*i.q'*(α*i.t')

/-- This bound only needs to hold for occupied windows. -/
def DivCap (S : Finset Index) (u : Blocks) (θ : ℕ) : Prop :=
  ∀ i ∈ S, (u.qset i).Nonempty → (i.q' * i.t').divisors.card ≤ θ

theorem signedNumerator (Δ q : ℕ) (α t : ℤ) :
    ((Δ:ℤ)*q*(α*t)).natAbs = Δ*q*(α.natAbs*t.natAbs) := by
  simp only [Int.natAbs_mul,Int.natAbs_natCast]

/-- The bound θ may be taken equal to τ in finite applications. A
separate cap gives better control when the Fourier radius grows. -/
theorem divCap (h : Joint S u B Q D F A G X Y τ Δ α)
    (s : Second S u Δ α) : DivCap S u τ := by
  rintro i hi ⟨q,hq⟩
  let p := u.box i q
  have eq : p.s.natAbs = Δ*α*(i.q'*i.t') := by
    rw [show p.s.natAbs = _ from s i hi q hq]
    ring
  have sp : 0 < p.s.natAbs := Int.natAbs_pos.mpr p.sn
  have tp : 0 < i.q'*i.t' := Nat.pos_of_mul_pos_left (eq ▸ sp : 0 < Δ*α*(i.q'*i.t'))
  have sm : i.q'*i.t' ≤ (goal p).natAbs := by
    rw [goal,Int.natAbs_mul]
    exact le_trans (Nat.le_of_dvd sp (eq.symm ▸ dvd_mul_left _ _))
      (Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr p.rn))
  have v := h.bound i hi q hq ((i.q'*i.t':ℕ):ℤ) (by exact_mod_cast tp.ne')
    (by rw [Int.natAbs_natCast]; exact sm.trans (Nat.le_add_left ..))
  simpa only [Int.natAbs_natCast] using v

abbrev Key := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def key (i : Index) : Key := (i.b,i.q',i.d₁,i.d₂,i.d₃,i.d₄,i.t')

theorem keyCount (h : ∀ i ∈ S, paired B Q D F i)
    (bp : 0 < B) (qp : 0 < Q) (dp : 0 < D) (fp : 0 < F) :
    (S.image key).card ≤ (2*B)*(2*Q)*(2*D)^4*(2*F) := by
  let all := interval B ×ˢ interval Q ×ˢ Icc (D^2) (4*D^2) ×ˢ Icc 1 1 ×ˢ
    Icc (D^2) (4*D^2) ×ˢ Icc 1 1 ×ˢ interval F
  have sub : S.image key ⊆ all := by
    apply image_subset_iff.mpr
    intro i hi
    obtain ⟨b,q,d₁,d₂,d₃,d₄,_,t'⟩ := h i hi
    simp only [all,key,mem_product]
    exact ⟨b,q,d₁,d₂,d₃,d₄,t'⟩
  have lim (v : ℕ) (hv : 0 < v) : (interval v).card ≤ 2*v := by
    rw [interval,Nat.card_Icc]
    omega
  have aux : (Icc (D^2) (4*D^2)).card ≤ 4*D^2 := by
    rw [Nat.card_Icc]
    have : 0 < D^2 := by positivity
    omega
  have one : (Icc (1:ℕ) 1).card ≤ 1 := by simp
  have b := lim _ bp
  have c := lim _ qp
  have d := lim _ fp
  apply le_trans (card_le_card sub)
  simp only [all,card_product]
  calc
    _ ≤ 2*B * (2*Q * (4*D^2 * (1 * (4*D^2 * (1 * (2*F)))))) := by
      gcongr
    _ = _ := by ring

theorem keyInj {k : Key} :
    Set.InjOn Index.t ↑(S.filter fun i => key i = k) := by
  intro u hu v hv e
  have eq := (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
  cases u
  cases v
  simp only [key,Prod.mk.injEq] at eq
  simp only [Index.mk.injEq]
  exact ⟨eq.1,eq.2.1,eq.2.2.1,eq.2.2.2.1,eq.2.2.2.2.1,eq.2.2.2.2.2.1,e,eq.2.2.2.2.2.2⟩

theorem keySame {u v : Index} (e : key u = key v) : u.q' * u.t' = v.q' * v.t' := by
  simp only [key,Prod.mk.injEq] at e
  rw [e.2.1,e.2.2.2.2.2.2]

/-- Sum all nine variable coordinates on one choice of signs. The
q support may vary with every one of the eight outer coordinates. -/
theorem traceGcdSum (h : ∀ i ∈ S, paired B Q D F i)
    (qs : ∀ i ∈ S, ∀ q ∈ u.qset i, q ∈ interval Q)
    (cap : DivCap S u θ)
    (bp : 0 < B) (qp : 0 < Q) (dp : 0 < D) (fp : 0 < F) :
    ∑ i ∈ S, ∑ q ∈ u.qset i, (i.q'*i.t').gcd (q*i.t) ≤
      512 * B * Q^2 * D^4 * F^2 * θ^2 := by
  let Z := θ^2 * (2*Q) * (2*F)
  let N (i : Index) := i.q' * i.t'
  have each (k : Key) :
      ∑ i ∈ S with key i = k, ∑ q ∈ u.qset i, (N i).gcd (q*i.t) ≤ Z := by
    let I := S.filter fun i => key i = k
    by_cases hit : ∃ i ∈ I, (u.qset i).Nonempty
    · obtain ⟨i,hi,hq⟩ := hit
      obtain ⟨si,ki⟩ := mem_filter.mp hi
      have ncap := cap i si hq
      obtain ⟨_,a,_,_,_,_,_,b⟩ := h i si
      have hn : 0 < N i := Nat.mul_pos (qp.trans_le (mem_Icc.mp a).1)
        (fp.trans_le (mem_Icc.mp b).1)
      have ht (j : Index) (hj : j ∈ I) : 0 < j.t ∧ j.t ≤ 2*F := by
        obtain ⟨_,_,_,_,_,_,c,_⟩ := h j (mem_filter.mp hj).1
        exact ⟨fp.trans_le (mem_Icc.mp c).1,(mem_Icc.mp c).2⟩
      have hq' (j : Index) (hj : j ∈ I) (q : ℕ) (hq : q ∈ u.qset j) :
          0 < q ∧ q ≤ 2*Q := by
        obtain ⟨p,r⟩ := mem_Icc.mp (qs j (mem_filter.mp hj).1 q hq)
        exact ⟨qp.trans_le p,r⟩
      calc
        _ = ∑ j ∈ I, ∑ q ∈ u.qset j, (N i).gcd (q*j.t) := by
          apply sum_congr rfl
          intro j hj
          rw [show N j = N i from keySame ((mem_filter.mp hj).2.trans ki.symm)]
        _ ≤ (N i).divisors.card^2 * (2*Q) * (2*F) := average hn ht keyInj hq'
        _ ≤ _ := by unfold Z N; gcongr
    · rw [sum_eq_zero (fun i hi => ?_)]
      · exact Nat.zero_le _
      · have empty : u.qset i = ∅ := not_nonempty_iff_eq_empty.mp (fun h => hit ⟨i,hi,h⟩)
        rw [empty,sum_empty]
  have maps (i : Index) (hi : i ∈ S) : key i ∈ S.image key := mem_image_of_mem _ hi
  rw [← sum_fiberwise_of_maps_to maps]
  calc
    _ ≤ ∑ _ ∈ S.image key, Z := sum_le_sum fun k _ => each k
    _ = (S.image key).card * Z := by rw [sum_const,smul_eq_mul]
    _ ≤ ((2*B)*(2*Q)*(2*D)^4*(2*F)) * Z := Nat.mul_le_mul_right _ (keyCount h bp qp dp fp)
    _ = _ := by unfold Z; ring

/-- Uniform scale including both short progression endpoints. -/
theorem uniformCount {p : Box} {V : Finset Entry} {q q' t t' : ℕ}
    (a : p.A ≤ 2*A) (xp : 1 ≤ X) (yp : 1 ≤ Y)
    (widths : p.K ≤ X*(p.b*p.m) ∧ p.K ≤ X*(p.b*p.n) ∧ p.H*p.H ≤ Y*p.b)
    (r : p.r.natAbs = Δ*q*(α*t)) (s : p.s.natAbs = Δ*q'*(α*t'))
    (bd : Budget p τ) (h : ∀ e ∈ V, Fits p e) :
    V.card ≤ (tab A X Y τ * (Δ*α)) * (q'*t').gcd (q*t) := by
  apply le_trans (jointCount bd h)
  have r' : p.r.natAbs = Δ*α*(q*t) := by rw [r]; ring
  have s' : p.s.natAbs = Δ*α*(q'*t') := by rw [s]; ring
  rw [r',s',Nat.gcd_mul_left,Nat.gcd_comm (q*t),mul_assoc (tab ..)]
  apply Nat.mul_le_mul_right
  apply le_trans (uniformScale τ a xp yp widths.1 widths.2.1 widths.2.2)
  exact le_of_eq (by unfold tab; ring)

/-- The new geometric count. At θ = τ this already follows from the
original Budget. With an independent cap θ only tab varies by radius. -/
theorem total (h : Joint S u B Q D F A G X Y τ Δ α)
    (s : Second S u Δ α) (cap : DivCap S u θ)
    (bp : 0 < B) (qp : 0 < Q) (dp : 0 < D) (fp : 0 < F)
    (xp : 1 ≤ X) (yp : 1 ≤ Y) :
    amount u S ≤ 512 * B * Q^2 * D^4 * F^2 * α * Δ * θ^2 * tab A X Y τ := by
  let C := tab A X Y τ * (Δ*α)
  calc
    _ ≤ ∑ i ∈ S, ∑ q ∈ u.qset i, C * (i.q'*i.t').gcd (q*i.t) := by
      refine sum_le_sum fun i hi => sum_le_sum fun q hq => ?_
      exact uniformCount (h.cap i hi q hq) xp yp (h.widths i hi q hq)
        (h.r i hi q hq) (s i hi q hq) (h.bound i hi q hq) (h.hits i hi q hq)
    _ = C * ∑ i ∈ S, ∑ q ∈ u.qset i, (i.q'*i.t').gcd (q*i.t) := by simp only [mul_sum]
    _ ≤ C * (512 * B * Q^2 * D^4 * F^2 * θ^2) :=
      Nat.mul_le_mul_left _ (traceGcdSum h.outer h.qs cap bp qp dp fp)
    _ = _ := by unfold C; ring

end Gap287.G41.Lift
end G41LiftTotal
