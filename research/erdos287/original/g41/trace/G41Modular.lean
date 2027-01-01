import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.ModEq
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Finite modular estimate for the reduced second trace. All congruences
    are on integers. In particular the representatives and the fixed
    numerators may be signed. -/
namespace Gap287.G41.Trace
open Finset
set_option maxHeartbeats 2000000

structure Box where
  b : ℕ
  m : ℕ
  n : ℕ
  r : ℤ
  s : ℤ
  A : ℕ
  H : ℕ
  K : ℕ
  bp : 0 < b
  mp : 0 < m
  np : 0 < n
  rn : r ≠ 0
  sn : s ≠ 0

structure Entry where
  x : ℕ
  y : ℕ
  z : ℕ
  w : ℕ
  i : ℕ
  j : ℕ
  r₁ : ℤ
  r₂ : ℤ
  s₁ : ℤ
  s₂ : ℤ
  deriving DecidableEq

def level (x y b : ℕ) := Nat.lcm (x*b) (y*b)

def Side (m x y b : ℕ) (a : ℤ) (z i : ℕ) (r t : ℤ) : Prop :=
  r ≡ a*z + (i:ℤ) * (x*b:ℕ) * y [ZMOD (x*b:ℕ) * (m:ℤ)] ∧
  t ≡ a*z + (i:ℤ) * (x*b:ℕ) * y [ZMOD (y*b:ℕ) * (m:ℤ)]

structure Fits (p : Box) (e : Entry) : Prop where
  xp : 0 < e.x
  yp : 0 < e.y
  xm : e.x ≤ p.A
  ym : e.y ≤ p.A
  zl : e.z < level e.x e.y p.b
  wl : e.w < level e.x e.y p.b
  inv : e.z * e.w ≡ 1 [MOD level e.x e.y p.b]
  im : e.i < p.m
  jn : e.j < p.n
  xmUnit : p.m.Coprime e.x
  ymUnit : p.m.Coprime e.y
  ynUnit : p.n.Coprime e.y
  low : p.r.natAbs < e.x*p.b ∧ p.s.natAbs < e.x*p.b
  low' : p.r.natAbs < e.y*p.b ∧ p.s.natAbs < e.y*p.b
  first : Side p.m e.x e.y p.b p.r e.z e.i e.r₁ e.r₂
  second : Side p.n e.x e.y p.b p.s e.w e.j e.s₁ e.s₂
  b₁ : e.r₁.natAbs ≤ p.H ∧ e.s₁.natAbs ≤ p.H
  b₂ : e.r₂.natAbs ≤ p.H ∧ e.s₂.natAbs ≤ p.H
  gap : (e.r₂-e.r₁).natAbs ≤ p.K ∧ (e.s₂-e.s₁).natAbs ≤ p.K

variable {m n x y z w i b : ℕ} {a r t : ℤ} {p : Box} {e : Entry}

theorem phase (h : Side m x y b a z i r t) :
    r ≡ a*z [ZMOD (x*b:ℕ)] ∧ t ≡ a*z [ZMOD (y*b:ℕ)] ∧
      (((b*m:ℕ):ℤ) ∣ t-r) := by
  have u := h.1.of_mul_right (m:ℤ)
  have v := h.2.of_mul_right (m:ℤ)
  refine ⟨u.trans (Int.add_modEq_left_iff.mpr ?_), v.trans (Int.add_modEq_left_iff.mpr ?_), ?_⟩
  · exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
  · refine ⟨(i:ℤ)*x, ?_⟩
    push_cast
    ring
  · have u' : r ≡ a*z + (i:ℤ)*(x*b:ℕ)*y [ZMOD (b*m:ℕ)] := by
      refine h.1.of_dvd ⟨x, ?_⟩
      push_cast
      ring
    have v' : t ≡ a*z + (i:ℤ)*(x*b:ℕ)*y [ZMOD (b*m:ℕ)] := by
      refine h.2.of_dvd ⟨y, ?_⟩
      push_cast
      ring
    exact Int.modEq_iff_dvd.mp (u'.trans v'.symm)

private lemma reduced {u v : ℤ} {h : ℕ}
    (pair : z*w ≡ 1 [MOD h]) (left : u ≡ p.r*z [ZMOD h])
    (right : v ≡ p.s*w [ZMOD h])
    (small : p.r.natAbs < h ∧ p.s.natAbs < h) :
    (h:ℤ) ∣ u*v - p.r*p.s ∧ u*v ≠ 0 := by
  have hinv : (z:ℤ) * w ≡ 1 [ZMOD h] := by exact_mod_cast (Int.natCast_modEq_iff.mpr pair)
  have q : p.r*p.s ≡ u*v [ZMOD h] := by
    have hv := hinv.symm.mul_left (p.r*p.s)
    rw [mul_one, show p.r*p.s*(z*w:ℤ) = p.r*z*(p.s*w) by ring] at hv
    exact hv.trans (left.mul right).symm
  refine ⟨Int.modEq_iff_dvd.mp q,mul_ne_zero ?_ ?_⟩
  · intro eq
    have hd : (h:ℤ) ∣ p.r := by
      have eqv := (left.symm.mul_right (w:ℤ)).symm
      rw [eq, zero_mul, mul_assoc] at eqv
      exact Int.modEq_zero_iff_dvd.mp (by simpa using (eqv.trans (hinv.mul_left p.r)).symm)
    have hh := Int.natAbs_dvd_natAbs.mpr hd
    rw [Int.natAbs_natCast] at hh
    exact small.1.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr p.rn) hh)
  · intro eq
    have hd : (h:ℤ) ∣ p.s := by
      have eqv := right.mul_left (z:ℤ)
      rw [eq,mul_zero,mul_left_comm] at eqv
      exact Int.modEq_zero_iff_dvd.mp (by simpa using (eqv.trans (hinv.mul_left p.s)).symm)
    have hh := Int.natAbs_dvd_natAbs.mpr hd
    rw [Int.natAbs_natCast] at hh
    exact small.2.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr p.sn) hh)

theorem products (h : Fits p e) :
    ((e.x*p.b:ℕ):ℤ) ∣ e.r₁*e.s₁ - p.r*p.s ∧ e.r₁*e.s₁ ≠ 0 ∧
    ((e.y*p.b:ℕ):ℤ) ∣ e.r₂*e.s₂ - p.r*p.s ∧ e.r₂*e.s₂ ≠ 0 := by
  have g := phase h.first
  have f := phase h.second
  have d₁ : e.x*p.b ∣ level e.x e.y p.b := Nat.dvd_lcm_left ..
  have d₂ : e.y*p.b ∣ level e.x e.y p.b := Nat.dvd_lcm_right ..
  have h₁ := reduced (p := p) (h.inv.of_dvd d₁) g.1 f.1 h.low
  exact ⟨h₁.1,h₁.2,reduced (p := p) (h.inv.of_dvd d₂) g.2.1 f.2.1 h.low'⟩

theorem rotation {j : ℕ} (hx : 0 < x*b) (hym : m.Coprime y)
    (hi : i < m) (hj : j < m)
    (h : Side m x y b a z i r t) (h' : Side m x y b a z j r t) : i = j := by
  have aux := Int.ModEq.add_left_cancel' _ (h.1.symm.trans h'.1)
  rw [show (i:ℤ)*(x*b:ℕ)*y = (x*b:ℕ)*(y*(i:ℤ)) by ring,
      show (j:ℤ)*(x*b:ℕ)*y = (x*b:ℕ)*(y*(j:ℤ)) by ring] at aux
  have v := Int.ModEq.mul_left_cancel' (by exact_mod_cast hx.ne' : ((x*b:ℕ):ℤ) ≠ 0) aux
  have w' : y*i ≡ y*j [MOD m] := by
    apply Int.natCast_modEq_iff.mp
    simpa only [Nat.cast_mul] using v
  exact (Nat.ModEq.cancel_left_of_coprime hym.gcd_eq_one w').eq_of_lt_of_lt hi hj

def liftCount (p : Box) (e : Entry) := Nat.gcd (level e.x e.y p.b) p.r.natAbs
def bucket (p : Box) (e : Entry) := e.z / (level e.x e.y p.b / liftCount p e)

theorem bucketBound (h : Fits p e) : bucket p e < liftCount p e := by
  have lp : 0 < level e.x e.y p.b := Nat.zero_lt_of_lt h.zl
  have dv : liftCount p e ∣ level e.x e.y p.b := Nat.gcd_dvd_left ..
  have hp : 0 < liftCount p e := Nat.gcd_pos_of_pos_left _ lp
  apply (Nat.div_lt_iff_lt_mul (Nat.div_pos (Nat.le_of_dvd lp dv) hp)).mpr
  rw [mul_comm,Nat.div_mul_cancel dv]
  exact h.zl

private lemma recoverUnit {z' c : ℕ}
    (pos : 0 < c) (eq : a*z ≡ a*z' [ZMOD c])
    (f : z / (c / Nat.gcd c a.natAbs) = z' / (c / Nat.gcd c a.natAbs)) :
    z = z' := by
  have w' := Int.ModEq.cancel_left_div_gcd (show (0:ℤ)<c by exact_mod_cast pos) eq
  rw [Int.gcd_def,Int.natAbs_natCast,← Int.natCast_ediv] at w'
  have hh := Int.natCast_modEq_iff.mp w'
  let d := c / Nat.gcd c a.natAbs
  calc
    z = z%d + d*(z/d) := (Nat.mod_add_div z d).symm
    _ = z'%d + d*(z'/d) := by rw [show z%d = z'%d from hh,show z/d = z'/d from f]
    _ = z' := Nat.mod_add_div z' d

theorem uniqueEntry {e' : Entry} (h : Fits p e) (h' : Fits p e')
    (x0 : e.x = e'.x) (y0 : e.y = e'.y)
    (fr : e.r₁ = e'.r₁) (fs : e.s₁ = e'.s₁)
    (gr : e.r₂ = e'.r₂) (gs : e.s₂ = e'.s₂)
    (b0 : bucket p e = bucket p e') : e = e' := by
  rcases e with ⟨x,y,z,w,i,j,r,t,s,v⟩
  rcases e' with ⟨x',y',z',w',i',j',r',t',s',v'⟩
  dsimp only at x0 y0 fr fs gr gs
  subst x' y' r' s' t' v'
  have lp := Nat.zero_lt_of_lt h.zl
  have pair : p.r*z ≡ p.r*z' [ZMOD level x y p.b] := by
    have g := phase h.first
    have g' := phase h'.first
    have both := Int.modEq_and_modEq_iff_modEq_lcm.mp
      (And.intro (g.1.symm.trans g'.1) (g.2.1.symm.trans g'.2.1))
    simpa only [Int.lcm_def,Int.natAbs_natCast,level] using both
  have zz : z = z' := recoverUnit lp pair b0
  subst z'
  have cop := Nat.coprime_of_mul_modEq_one _ h.inv
  have ww : w = w' := (Nat.ModEq.cancel_left_of_coprime cop.symm.gcd_eq_one
    (h.inv.trans h'.inv.symm)).eq_of_lt_of_lt h.wl h'.wl
  subst w'
  have pos := Nat.mul_pos h.xp p.bp
  have ii : i = i' := rotation pos h.ymUnit h.im h'.im h.first h'.first
  have jj : j = j' := rotation pos h.ynUnit h.jn h'.jn h.second h'.second
  subst i' j'
  rfl

/-- The modulus of the rotation can be larger than q. There is no need
for q to be coprime to b, or for either multiplier to be squarefree. -/
theorem smallLift {q f : ℕ} (h : Fits p e) (div : q ∣ p.m)
    (fa : p.r.natAbs = q*f) : liftCount p e ≤ p.b.gcd q * f := by
  let c := level e.x e.y p.b
  have hxy : c ∣ (e.x*e.y)*p.b := by
    apply Nat.lcm_dvd
    · exact ⟨e.y,by ring⟩
    · exact ⟨e.x,by ring⟩
  have d1 : c.gcd q ∣ q := Nat.gcd_dvd_right ..
  have d2 : c.gcd q ∣ c := Nat.gcd_dvd_left ..
  have cop := (h.xmUnit.mul_right h.ymUnit).of_dvd_left (dvd_trans d1 div)
  have bd : c.gcd q ∣ p.b := cop.dvd_of_dvd_mul_left (dvd_trans d2 hxy)
  have d3 : liftCount p e ∣ (c*f).gcd (q*f) := by
    rw [← fa]
    exact Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left ..) (dvd_mul_right ..)) (Nat.gcd_dvd_right ..)
  rw [Nat.gcd_mul_right] at d3
  have pos : 0 < q*f := fa ▸ Int.natAbs_pos.mpr p.rn
  have fq : 0 < f := Nat.pos_of_mul_pos_left pos
  have pos' := Nat.mul_pos (Nat.gcd_pos_of_pos_left q p.bp) fq
  exact Nat.le_of_dvd pos' (dvd_trans d3 (Nat.mul_dvd_mul_right (Nat.dvd_gcd bd d1) f))

/-- Count values of one residue class in a closed integer interval.
The reference residue and the centre can differ. -/
theorem progression {V : Finset ℤ} {center target : ℤ} {H d : ℕ}
    (h : ∀ v ∈ V, (v-center).natAbs ≤ H ∧ (d:ℤ) ∣ v-target) :
    V.card ≤ 2*H/d + 1 := by
  let key := fun v : ℤ => (v-center+H).toNat
  have hk (v) (hv : v ∈ V) : (key v : ℤ) = v-center+H ∧ key v ≤ 2*H := by
    have b := (h v hv).1
    unfold key
    omega
  have inj : Set.InjOn (fun v => key v / d) ↑V := by
    intro u hu v hv eq
    have dv : (d:ℤ) ∣ (key v:ℤ)-key u := by
      rw [(hk v hv).1,(hk u hu).1,show v-center+H-(u-center+H) = (v-target)-(u-target) by ring]
      exact dvd_sub (h v hv).2 (h u hu).2
    have e : key u % d = key v % d :=
      Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr dv)
    have g := Nat.mod_add_div (key u) d
    rw [e,show key u / d = key v / d from eq,Nat.mod_add_div] at g
    have h1 := (hk v hv).1
    have h2 := (hk u hu).1
    omega
  rw [← card_range (2*H/d+1)]
  apply card_le_card_of_injOn (fun v => key v / d) _ inj
  intro v hv
  exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hk v hv).2))

/-- Any bound on each image fiber can be used recursively, with the
previous restrictions retained on every subsequent fiber. -/
lemma branch {α β : Type} [DecidableEq β] {S : Finset α} {B C : ℕ} {f : α → β}
    (h : (S.image f).card ≤ B)
    (cost : ∀ e ∈ S, ∀ V ⊆ S, (∀ a ∈ V, f a = f e) → V.card ≤ C) :
    S.card ≤ B*C := by
  rw [mul_comm B]
  refine le_trans (card_le_mul_card_image (f := f) S C ?_) (Nat.mul_le_mul_left C h)
  intro y hy
  obtain ⟨e,he,rfl⟩ := mem_image.mp hy
  exact cost e he _ (filter_subset ..) (fun _ hx => (mem_filter.mp hx).2)

lemma factorCount {V : Finset ℤ} {d : ℤ} (hd : d ≠ 0) (h : ∀ v ∈ V, v ∣ d) :
    V.card ≤ 2 * d.natAbs.divisors.card := by
  let D := d.natAbs.divisors
  have sub : V ⊆ D.image (fun n : ℕ => (n:ℤ)) ∪ D.image (fun n : ℕ => -(n:ℤ)) := by
    intro v hv
    have inc : v.natAbs ∈ D := Nat.mem_divisors.mpr
      ⟨Int.natAbs_dvd_natAbs.mpr (h v hv),by omega⟩
    rcases le_or_gt 0 v with h' | h'
    · exact mem_union.mpr (.inl (mem_image.mpr ⟨_,inc,by omega⟩))
    · exact mem_union.mpr (.inr (mem_image.mpr ⟨_,inc,by omega⟩))
  rw [two_mul]
  exact le_trans (card_le_card sub) (le_trans (card_union_le ..)
    (Nat.add_le_add card_image_le card_image_le))

lemma modulusCount {V : Finset ℕ} {d : ℤ} (hd : d ≠ 0) (h : ∀ v ∈ V, (v:ℤ) ∣ d) :
    V.card ≤ d.natAbs.divisors.card := by
  apply card_le_card
  intro v hv
  have t := Int.natAbs_dvd_natAbs.mpr (h v hv)
  rw [Int.natAbs_natCast] at t
  exact Nat.mem_divisors.mpr ⟨t,by omega⟩

abbrev Pair := ℤ × ℤ
def L (e : Entry) : Pair := (e.r₁,e.s₁)
def R (e : Entry) : Pair := (e.r₂,e.s₂)
def val (t : Pair) := t.1*t.2
def goal (p : Box) := p.r*p.s
def width (p : Box) := 2*(p.H*p.H)/p.b+1
def offsets (p : Box) := (2*p.K/(p.b*p.m)+1) * (2*p.K/(p.b*p.n)+1)
def price (p : Box) (τ : ℕ) (t : Pair) := if val t = goal p then p.A else τ
def Budget (p : Box) (τ : ℕ) : Prop :=
  ∀ d : ℤ, d ≠ 0 → d.natAbs ≤ p.H*p.H + (goal p).natAbs → d.natAbs.divisors.card ≤ τ

structure Picks (p : Box) (t : Pair) (x : ℕ) : Prop where
  pos : 0 < x
  high : x ≤ p.A
  small : (val t).natAbs ≤ p.H*p.H
  nz : val t ≠ 0
  dv : ((x*p.b:ℕ):ℤ) ∣ val t - goal p

lemma leftFacts (h : Fits p e) : Picks p (L e) e.x := by
  refine ⟨h.xp,h.xm,?_,(products h).2.1,(products h).1⟩
  exact (Int.natAbs_mul ..).le.trans (Nat.mul_le_mul h.b₁.1 h.b₁.2)

lemma rightFacts (h : Fits p e) : Picks p (R e) e.y := by
  refine ⟨h.yp,h.ym,?_,(products h).2.2.2,(products h).2.2.1⟩
  exact (Int.natAbs_mul ..).le.trans (Nat.mul_le_mul h.b₂.1 h.b₂.2)

variable {τ G : ℕ} {V : Finset Entry}

lemma productImage {f : Entry → Pair} {a : Entry → ℕ}
    (h : ∀ e ∈ V, Picks p (f e) (a e)) :
    ((V.image f).image val).card ≤ width p := by
  apply progression (center := 0) (target := goal p)
  intro v hv
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hv
  obtain ⟨e,he,rfl⟩ := mem_image.mp ht
  rw [sub_zero]
  have aux := (h e he).dv
  rw [Nat.cast_mul] at aux
  exact ⟨(h e he).small,dvd_trans (dvd_mul_left ..) aux⟩

lemma pairCount {f : Entry → Pair} {a : Entry → ℕ} {W : ℕ}
    (bd : Budget p τ) (h : ∀ e ∈ V, Picks p (f e) (a e))
    (hv : ((V.image f).image val).card ≤ W) :
    (V.image f).card ≤ W*(2*τ) := by
  apply branch hv
  intro t ht U _ fix
  obtain ⟨e,he,rfl⟩ := mem_image.mp ht
  have prop := h e he
  have inj : Set.InjOn (fun v : Pair => v.1) ↑U := by
    rintro ⟨r,s⟩ h₁ ⟨r',s'⟩ h₂ eq
    change r = r' at eq
    subst r'
    have a1 : r*s = val (f e) := fix _ h₁
    have a2 : r*s' = val (f e) := fix _ h₂
    have hn : r ≠ 0 := by
      intro zero
      exact prop.nz (by rw [← a1,zero,zero_mul])
    rw [mul_left_cancel₀ hn (a1.trans a2.symm)]
  rw [← card_image_iff.mpr inj]
  refine le_trans (factorCount prop.nz ?_)
    (Nat.mul_le_mul_left 2 (bd _ prop.nz (le_trans prop.small (Nat.le_add_right ..))))
  intro v hv'
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hv'
  exact ⟨u.2,(fix u hu).symm⟩

lemma exactCount {f : Entry → Pair} {a : Entry → ℕ}
    (bd : Budget p τ) (h : ∀ e ∈ V, Picks p (f e) (a e))
    (ex : ∀ e ∈ V, val (f e) = goal p) :
    (V.image f).card ≤ 2*τ := by
  have ht : ∀ v ∈ (V.image f).image val, v = goal p := by
    intro v hv
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hv
    obtain ⟨e,he,rfl⟩ := mem_image.mp ht
    exact ex _ he
  simpa only [one_mul] using pairCount bd h (card_le_one.mpr
    (fun _ ha _ hb => (ht _ ha).trans (ht _ hb).symm))

lemma coordinate {t : Pair} {a : Entry → ℕ}
    (bd : Budget p τ) (h : ∀ e ∈ V, Picks p t (a e)) :
    (V.image a).card ≤ price p τ t := by
  unfold price
  split
  · have sub : V.image a ⊆ Icc 1 p.A := image_subset_iff.mpr
      fun e he => mem_Icc.mpr ⟨(h e he).pos,(h e he).high⟩
    simpa using card_le_card sub
  · rename_i hn
    have hd := sub_ne_zero.mpr hn
    rcases V.eq_empty_or_nonempty with h0 | ⟨e,he⟩
    · simp [h0]
    refine le_trans (modulusCount hd ?_) (bd _ hd
      ((Int.natAbs_sub_le ..).trans (Nat.add_le_add_right (h e he).small _)))
    intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    have dv := (h u hu).dv
    rw [Nat.cast_mul] at dv
    exact dvd_trans (dvd_mul_right ..) dv

/-- After the two signed pairs are fixed there are two factor choices
and a single lift index. The inverse and rotations are not free. -/
theorem fixed {l r : Pair} (bd : Budget p τ)
    (h : ∀ e ∈ V, Fits p e) (g : ∀ e ∈ V, liftCount p e ≤ G)
    (fl : ∀ e ∈ V, L e = l) (fr : ∀ e ∈ V, R e = r) :
    V.card ≤ price p τ l * (price p τ r * G) := by
  have xc : (V.image Entry.x).card ≤ price p τ l :=
    coordinate bd fun e he => (fl e he) ▸ leftFacts (h e he)
  have yc : (V.image Entry.y).card ≤ price p τ r :=
    coordinate bd fun e he => (fr e he) ▸ rightFacts (h e he)
  refine le_trans ?_ (Nat.mul_le_mul xc (Nat.mul_le_mul_right G yc))
  rw [← card_range G, ← card_product, ← card_product]
  apply card_le_card_of_injOn (fun e => (e.x,e.y,bucket p e))
  · intro e he
    exact mem_product.mpr ⟨mem_image_of_mem _ he,mem_product.mpr
      ⟨mem_image_of_mem _ he,mem_range.mpr (lt_of_lt_of_le (bucketBound (h _ he)) (g _ he))⟩⟩
  · intro e he e' he' eq
    have key := Prod.mk.inj eq
    have key' := Prod.mk.inj key.2
    have h1 := Prod.mk.inj ((fl _ he).trans (fl _ he').symm)
    have h2 := Prod.mk.inj ((fr _ he).trans (fr _ he').symm)
    exact uniqueEntry (h _ he) (h _ he') key.1 key'.1 h1.1 h1.2 h2.1 h2.2 key'.2

def Close (p : Box) (l r : Pair) : Prop :=
  ((r.1-l.1).natAbs ≤ p.K ∧ ((p.b*p.m:ℕ):ℤ) ∣ r.1-l.1) ∧
  ((r.2-l.2).natAbs ≤ p.K ∧ ((p.b*p.n:ℕ):ℤ) ∣ r.2-l.2)

lemma forward (h : Fits p e) : Close p (L e) (R e) :=
  ⟨⟨h.gap.1,(phase h.first).2.2⟩,⟨h.gap.2,(phase h.second).2.2⟩⟩

lemma backward (h : Fits p e) : Close p (R e) (L e) := by
  have g := forward h
  unfold Close
  rw [show (L e).1 - (R e).1 = -((R e).1 - (L e).1) by ring,
      show (L e).2 - (R e).2 = -((R e).2 - (L e).2) by ring,
      Int.natAbs_neg,Int.natAbs_neg,dvd_neg,dvd_neg]
  exact g

lemma nearby {l : Pair} {f : Entry → Pair}
    (h : ∀ e ∈ V, Close p l (f e)) :
    (V.image f).card ≤ offsets p := by
  let X := V.image (fun e => (f e).1)
  let Y := V.image (fun e => (f e).2)
  have c : V.image f ⊆ X ×ˢ Y := image_subset_iff.mpr fun e he =>
    mem_product.mpr ⟨mem_image_of_mem _ he,mem_image_of_mem _ he⟩
  apply le_trans (card_le_card c)
  rw [card_product]
  apply Nat.mul_le_mul
  · apply progression (center := l.1) (target := l.1)
    intro t ht
    obtain ⟨e,he,rfl⟩ := mem_image.mp ht
    exact (h _ he).1
  · apply progression (center := l.2) (target := l.2)
    intro t ht
    obtain ⟨e,he,rfl⟩ := mem_image.mp ht
    exact (h _ he).2

lemma twice {f g : Entry → Pair} {a b c : ℕ}
    (h : (V.image f).card ≤ a)
    (k : ∀ l, ∀ W ⊆ V, (∀ e ∈ W, f e = l) → (W.image g).card ≤ b)
    (last : ∀ l r, ∀ W ⊆ V, (∀ e ∈ W, f e = l) → (∀ e ∈ W, g e = r) → W.card ≤ c) :
    V.card ≤ a*(b*c) := by
  apply branch h
  intro e _ W hw same
  apply branch (k _ _ hw same)
  intro e' _ Z hz same'
  exact last _ _ _ (Subset.trans hz hw) (fun x hx => same _ (hz hx)) same'

/-- Leave the size of a free multiplier visible on each branch.
The first two summands start on the left, the third starts on the right. -/
def cost (p : Box) (τ G : ℕ) :=
  ((2*τ * (2*τ * (p.A * (p.A * G))) +
    2*τ * (offsets p * (p.A * (τ * G)))) +
   (2*τ * (offsets p * (τ * (p.A * G))) +
    width p * (2*τ) * (offsets p * (τ * (τ * G)))))

lemma separate {a b : ℕ} (P : Entry → Prop)
    (yes : ∀ W ⊆ V, (∀ e ∈ W, P e) → W.card ≤ a)
    (no : ∀ W ⊆ V, (∀ e ∈ W, ¬P e) → W.card ≤ b) :
    V.card ≤ a+b := by
  classical
  rw [← card_filter_add_card_filter_not P]
  exact Nat.add_le_add (yes _ (filter_subset ..) (fun _ h => (mem_filter.mp h).2))
    (no _ (filter_subset ..) (fun _ h => (mem_filter.mp h).2))

theorem traceCount (bd : Budget p τ)
    (h : ∀ e ∈ V, Fits p e) (g : ∀ e ∈ V, liftCount p e ≤ G) :
    V.card ≤ cost p τ G := by
  have finish (l r : Pair) (W : Finset Entry) (hw : W ⊆ V)
      (fl : ∀ e ∈ W, L e = l) (fr : ∀ e ∈ W, R e = r)
      (a b : ℕ) (ha : ∀ e ∈ W, price p τ (L e) = a)
      (hb : ∀ e ∈ W, price p τ (R e) = b) :
      W.card ≤ a * (b * G) := by
    rcases W.eq_empty_or_nonempty with h0 | ⟨e,he⟩
    · simp [h0]
    rw [← ha e he,← hb e he,fl e he,fr e he]
    exact fixed bd (fun u hu => h _ (hw hu)) (fun u hu => g _ (hw hu)) fl fr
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
          (fun _ he => if_pos (exl _ (hu (hs he)))) (fun _ he => if_pos (exr _ (hs he)))
    · intro U hu nexr
      have sub := Subset.trans hu hw
      apply twice (f := L) (g := R) (exactCount bd
        (fun _ he => leftFacts (h _ (sub he))) (fun _ he => exl _ (hu he)))
      · intro l S hs fl
        exact nearby (l := l) fun e he => (fl e he) ▸ forward (h _ (sub (hs he)))
      · intro l r S hs fl fr
        exact finish l r S (Subset.trans hs sub) fl fr _ _
          (fun _ he => if_pos (exl _ (hu (hs he)))) (fun _ he => if_neg (nexr _ (hs he)))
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
          (fun _ he => if_neg (nexl _ (hu (hs he)))) (fun _ he => if_pos (exr _ (hs he)))
    · intro U hu nexr
      have sub := Subset.trans hu hw
      have pick := fun e (he : e ∈ U) => leftFacts (h _ (sub he))
      apply twice (f := L) (g := R) (pairCount bd pick (productImage pick))
      · intro l S hs fl
        exact nearby (l := l) fun e he => (fl e he) ▸ forward (h _ (sub (hs he)))
      · intro l r S hs fl fr
        exact finish l r S (Subset.trans hs sub) fl fr _ _
          (fun _ he => if_neg (nexl _ (hu (hs he)))) (fun _ he => if_neg (nexr _ (hs he)))

/-- The finite estimate at the reduced level, for all possible signs and
all sizes including singletons. In the application q is the full Δq and
f is the absolute value of αt. -/
theorem reducedCount {q f : ℕ} (bd : Budget p τ)
    (h : ∀ e ∈ V, Fits p e) (div : q ∣ p.m) (fa : p.r.natAbs = q*f) :
    V.card ≤ cost p τ (p.b.gcd q * f) :=
  traceCount bd h fun _ he => smallLift (h _ he) div fa

/-- One weighted column of the finite estimate. The gcd must stay
inside this sum when q varies. -/
lemma multiples {Q d : ℕ} {S : Finset ℕ} (hd : 0 < d)
    (hf : ∀ q ∈ S, 0 < q ∧ q ≤ Q) :
    (∑ q ∈ S, if d ∣ q then d else 0) ≤ Q := by
  let T := S.filter (fun q => d ∣ q)
  have inj : Set.InjOn (fun q : ℕ => q/d) ↑T := by
    intro k hk l hl eq
    change k/d = l/d at eq
    rw [← Nat.div_mul_cancel (mem_filter.mp hk).2,eq,Nat.div_mul_cancel (mem_filter.mp hl).2]
  have cnt : T.card ≤ (Icc 1 (Q/d)).card := by
    refine card_le_card_of_injOn _ ?_ inj
    intro q hq
    obtain ⟨e,h⟩ := mem_filter.mp hq
    have qpos := hf q e
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd qpos.1 h) hd,
      Nat.div_le_div_right qpos.2⟩
  rw [Nat.card_Icc] at cnt
  simp only [Nat.add_sub_cancel] at cnt
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact le_trans (Nat.mul_le_mul_right d cnt) (Nat.div_mul_le_self ..)

theorem gcdSum {Q : ℕ} {S : Finset ℕ} (hb : 0 < b)
    (hf : ∀ q ∈ S, 0 < q ∧ q ≤ Q) :
    ∑ q ∈ S, b.gcd q ≤ b.divisors.card * Q := by
  calc
    _ ≤ ∑ q ∈ S, ∑ d ∈ b.divisors, if d ∣ q then d else 0 := by
      apply sum_le_sum
      intro q _
      have mem : b.gcd q ∈ b.divisors := Nat.mem_divisors.mpr
        ⟨Nat.gcd_dvd_left ..,hb.ne'⟩
      have v := single_le_sum (s := b.divisors) (f := fun d => if d ∣ q then d else 0)
        (fun _ _ => Nat.zero_le _) mem
      simpa only [if_pos (Nat.gcd_dvd_right b q)] using v
    _ ≤ _ := by
      rw [sum_comm]
      simpa only [nsmul_eq_mul,Nat.cast_id] using sum_le_card_nsmul b.divisors
        (fun d => ∑ q ∈ S, if d ∣ q then d else 0) Q
        (fun d hd => multiples (Nat.pos_of_mem_divisors hd) hf)

/-- Four sectors after collecting equal terms. -/
def scale (τ A W O : ℕ) := 4*τ^2*A^2 + 4*τ^2*A*O + 2*τ^3*W*O

theorem collect (p : Box) (τ G : ℕ) :
    cost p τ G = scale τ p.A (width p) (offsets p) * G := by
  unfold cost scale
  ring

/-- Allow the box and its representatives to vary with q after averaging
at the actual b = Δ*b₀. The other parameters of the trace are fixed. -/
theorem averageCount {Δ b₀ Q f U : ℕ} {S : Finset ℕ}
    {family : ℕ → Box} {choices : ℕ → Finset Entry}
    (pos : 0 < b₀)
    (inQ : ∀ q ∈ S, 0 < q ∧ q ≤ Q)
    (same : ∀ q ∈ S, (family q).b = Δ*b₀)
    (div : ∀ q ∈ S, Δ*q ∣ (family q).m)
    (fa : ∀ q ∈ S, (family q).r.natAbs = Δ*q*f)
    (bd : ∀ q ∈ S, Budget (family q) τ)
    (size : ∀ q ∈ S, scale τ (family q).A (width (family q)) (offsets (family q)) ≤ U)
    (h : ∀ q ∈ S, ∀ e ∈ choices q, Fits (family q) e) :
    ∑ q ∈ S, (choices q).card ≤ U * ((Δ*(b₀.divisors.card*Q))*f) := by
  calc
    _ ≤ ∑ q ∈ S, U * ((Δ*b₀.gcd q)*f) := by
      apply sum_le_sum
      intro q hq
      have v := reducedCount (bd q hq) (h q hq) (div q hq) (fa q hq)
      rw [collect,same q hq,Nat.gcd_mul_left] at v
      exact le_trans v (Nat.mul_le_mul_right _ (size q hq))
    _ ≤ _ := by
      rw [← mul_sum,← sum_mul,← mul_sum]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (gcdSum pos inQ)))

/-- Keep the endpoint errors from counting a short progression. X
bounds either offset divided by its step. Y bounds H squared over b. -/
theorem uniformScale {A X Y : ℕ} (τ : ℕ) (ha : p.A ≤ A)
    (hx : 1 ≤ X) (hy : 1 ≤ Y)
    (km : p.K ≤ X*(p.b*p.m)) (kn : p.K ≤ X*(p.b*p.n)) (hh : p.H*p.H ≤ Y*p.b) :
    scale τ p.A (width p) (offsets p) ≤
      4*τ^2*A^2 + 36*τ^2*A*X^2 + 54*τ^3*Y*X^2 := by
  have prog (v d u : ℕ) (du : 0 < d) (hu : 1 ≤ u) (hv : v ≤ u*d) :
      2*v/d+1 ≤ 3*u := by
    have f := Nat.div_le_div_right (c := d) (Nat.mul_le_mul_left 2 hv)
    rw [← mul_assoc,Nat.mul_div_cancel _ du] at f
    omega
  have off : offsets p ≤ 3*X*(3*X) := Nat.mul_le_mul
    (prog _ _ _ (Nat.mul_pos p.bp p.mp) hx km)
    (prog _ _ _ (Nat.mul_pos p.bp p.np) hx kn)
  have wid : width p ≤ 3*Y := prog _ _ _ p.bp hy hh
  calc
    _ ≤ scale τ A (3*Y) (3*X*(3*X)) :=
      Nat.add_le_add (Nat.add_le_add
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha 2))
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) off))
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ wid) off)
    _ = _ := by
      unfold scale
      ring

#print axioms phase
#print axioms products
#print axioms rotation
#print axioms bucketBound
#print axioms uniqueEntry
#print axioms smallLift
#print axioms progression
#print axioms fixed
#print axioms traceCount
#print axioms reducedCount
#print axioms gcdSum
#print axioms collect
#print axioms averageCount
#print axioms uniformScale
end Gap287.G41.Trace
