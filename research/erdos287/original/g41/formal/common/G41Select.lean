import G41Rational
import G41Size
import G41Pool

/-! Fix the labels before converting arguments to sites. A greedy selection
is needed only for coincidences across the left and right labels. -/
namespace Gap287.G41.Common
open Finset Real
set_option maxHeartbeats 2200000

def Valid (M p : ℕ) : Prop :=
  G32.GoodPrime M p ∧ (M:ℝ)^(0.99:ℝ) < (p:ℝ)

def Raw (M a b z : ℕ) : Prop :=
  29970*M < 80001*z ∧ z+1 ≤ M ∧
  ∃ p q, Valid M p ∧ Valid M q ∧ z = a*p ∧ z+1 = b*q

variable {M k a b i j n z : ℕ} {Y Z : Finset ℕ}

/-- For fixed positive multipliers the prime on either side determines the pair.
Each pair conflicts with at most itself and two others. -/
private lemma thin {p q : ℕ → ℕ}
    (ip : ∀ i ∈ Z, ∀ j ∈ Z, p i = p j → i = j)
    (iq : ∀ i ∈ Z, ∀ j ∈ Z, q i = q j → i = j)
    (ne : ∀ i ∈ Z, p i ≠ q i) :
    ∃ Y ⊆ Z, Z.card ≤ 3*Y.card ∧ ∀ i ∈ Y, ∀ j ∈ Y, p i ≠ q j := by
  classical
  let rel := fun i j => i = j ∨ p i = q j ∨ q i = p j
  have sym {i j : ℕ} (t : rel i j) : rel j i := by
    rcases t with t|t|t
    · exact Or.inl t.symm
    · exact Or.inr (Or.inr t.symm)
    · exact Or.inr (Or.inl t.symm)
  have cap (i : ℕ) (_ : i ∈ Z) : (Z.filter (rel i)).card ≤ 3 := by
    let U := Z.filter (fun j => p i = q j)
    let V := Z.filter (fun j => q i = p j)
    have sub : Z.filter (rel i) ⊆ insert i (U ∪ V) := by
      intro j hj
      obtain ⟨w,t⟩ := mem_filter.mp hj
      rcases t with t|t|t
      · exact mem_insert.mpr (Or.inl t.symm)
      · exact mem_insert.mpr (Or.inr (mem_union.mpr (Or.inl (mem_filter.mpr ⟨w,t⟩))))
      · exact mem_insert.mpr (Or.inr (mem_union.mpr (Or.inr (mem_filter.mpr ⟨w,t⟩))))
    have l := (card_le_card sub).trans (card_insert_le _ _)
    have c := card_union_le U V
    have u : U.card ≤ 1 := G38.unitBound iq (p i)
    have v : V.card ≤ 1 := G38.unitBound ip (q i)
    omega
  obtain ⟨Y,ys,dif,bound⟩ := G38.pack rel sym Z (fun _ _ => Or.inl rfl) cap
  refine ⟨Y,ys,bound,?_⟩
  intro i hi j hj e
  by_cases eq : i = j
  · subst j
    exact ne i (ys hi) e
  exact dif i hi j hj eq (Or.inr (Or.inl e))

/-- Remove coincidences, then identify a single prime function on all sites. -/
theorem select (big : 0 < M) (size : 3*((M:ℝ) / (log M)^(250*k)) < Z.card)
    (power : (M:ℝ)^(0.999:ℝ) < (M:ℝ) / (log M)^(250*k))
    (small : (a:ℝ) < (log M)^(1/8:ℝ) ∧ (b:ℝ) < (log M)^(1/8:ℝ))
    (sep : ∀ i ∈ Z, ∀ j ∈ Z, i < j → i+1 < j)
    (raw : ∀ z ∈ Z, Raw M a b z) :
    ∃ Y p, CommonSet M k a b Y p := by
  have nz : 0 < Z.card := by
    have lt := lt_trans (show (0:ℝ) < 3*((M:ℝ) / (log M)^(250*k)) from
      mul_pos (by norm_num) ((rpow_pos_of_pos (by positivity) _).trans power)) size
    exact_mod_cast lt
  obtain ⟨w,hw⟩ := card_pos.mp nz
  obtain ⟨lo,_,u,v,_,_,l,r⟩ := raw w hw
  have ap : 0 < a := Nat.pos_of_mul_pos_right (show 0 < a*u by omega)
  have bp : 0 < b := Nat.pos_of_mul_pos_right (show 0 < b*v by omega)
  have cop : a.Coprime b := Nat.Coprime.of_dvd (show a ∣ w from ⟨u,l⟩)
    (show b ∣ w+1 from ⟨v,r⟩) (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _))
  let p := fun z => z/a
  let q := fun z => (z+1)/b
  have atZ (z) (hz : z ∈ Z) : Valid M (p z) ∧ Valid M (q z) ∧ z = a*p z ∧ z+1 = b*q z := by
    obtain ⟨_,_,p',q',hp,hq,lp,rq⟩ := raw z hz
    have ep : p z = p' := by unfold p; rw [lp,Nat.mul_div_cancel_left _ ap]
    have eq : q z = q' := by unfold q; rw [rq,Nat.mul_div_cancel_left _ bp]
    rw [ep,eq]
    exact ⟨hp,hq,lp,rq⟩
  have ip (i) (hi : i ∈ Z) (j) (hj : j ∈ Z) (e : p i = p j) : i = j :=
    (atZ i hi).2.2.1.trans ((congrArg (a * ·) e).trans (atZ j hj).2.2.1.symm)
  have iq (i) (hi : i ∈ Z) (j) (hj : j ∈ Z) (e : q i = q j) : i = j :=
    Nat.add_right_cancel ((atZ i hi).2.2.2.trans ((congrArg (b * ·) e).trans (atZ j hj).2.2.2.symm))
  have ne (i) (hi : i ∈ Z) (e : p i = q i) : False := by
    obtain ⟨hp,_,lp,rq⟩ := atZ i hi
    have dl : p i ∣ i := ⟨a,lp.trans (Nat.mul_comm a _)⟩
    have dr : p i ∣ i+1 := ⟨b,by rw [e,Nat.mul_comm]; exact rq⟩
    exact hp.1.1.not_dvd_one ((Nat.dvd_add_iff_right dl).mpr dr)
  obtain ⟨Y,sub,bd,fresh⟩ := thin ip iq ne
  let F := fun x => if x ∈ Y then p x else q (x-1)
  have left (i) (hi : i ∈ Y) : F i = p i := if_pos hi
  have right (i) (hi : i ∈ Y) : F (i+1) = q i := by
    have off : i+1 ∉ Y := fun h => (lt_irrefl _) (sep i (sub hi) _ (sub h) (Nat.lt_succ_self i))
    simp [F,off]
  refine ⟨Y,F,⟨ap,bp⟩,small,cop,?_,power,fun i hi j hj => sep i (sub hi) j (sub hj),?_,?_,?_⟩
  · have bd' : (Z.card:ℝ) ≤ 3*Y.card := by exact_mod_cast bd
    linarith only [size,bd']
  · intro i hi
    rw [left i hi,right i hi]
    exact ⟨(raw i (sub hi)).1,(raw i (sub hi)).2.1,(atZ i (sub hi)).2.2⟩
  · intro i hi
    rcases mem_union.mp hi with hi|hi
    · rw [left i hi]
      obtain ⟨⟨hp,gp⟩,_,lp,_⟩ := atZ i (sub hi)
      exact ⟨hp,gp,⟨a,lp.trans (Nat.mul_comm a _)⟩⟩
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      rw [right j hj]
      obtain ⟨_,⟨hq,gq⟩,_,rq⟩ := atZ j (sub hj)
      exact ⟨hq,gq,⟨b,rq.trans (Nat.mul_comm b _)⟩⟩
  · intro x hx y hy e
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
    · rw [left x hx,left y hy] at e
      exact ip x (sub hx) y (sub hy) e
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      rw [left x hx,right j hj] at e
      exact (fresh x hx j hj e).elim
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      rw [right i hi,left y hy] at e
      exact (fresh y hy i hi e.symm).elim
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      rw [right i hi,right j hj] at e
      exact congrArg (· + 1) (iq i (sub hi) j (sub hj) e)

variable {B : Forms} {R E : Finset ℕ}

theorem spread (hi : i ∈ range B.k) (hj : j ∈ range B.k) (hit : eligible B n i j) :
    29999*B.S ≤ 10000*(B.h j-B.h i) ∧ 10000*(B.h j-B.h i) ≤ 80001*B.S ∧
    0 < B.h j-B.h i ∧ 2*(B.h j-B.h i) < B.D := by
  obtain ⟨il,iu⟩ := B.shift i hi
  obtain ⟨jl,ju⟩ := B.shift j hj
  have l := Nat.mul_le_mul_right B.S hit.2.2.1
  have u := Nat.mul_le_mul_right B.S hit.2.2.2
  rw [Nat.add_mul] at l u
  have := B.sp
  have := B.dp
  omega

/-- Divide both values by their common shift difference and retain the strict
left endpoint, including the exact decimal ratio. -/
theorem location (big : Family.threshold (Family.exponent 4083 4079) ≤ M)
    (hi : i ∈ range B.k) (hj : j ∈ range B.k) (hn : n ∈ pooled B M R)
    (hit : eligible B n i j) :
    let d := B.h j - B.h i
    let z := G38.loc B.D B.u (B.h i) d n
    d*z = B.D*n + (B.u+B.h i) ∧ Raw M (B.c i/d) (B.c j/d) z := by
  obtain ⟨r,_,hr⟩ := mem_biUnion.mp hn
  let C : Forms := {B with r := r}
  have hh : n ∈ C.sample M := hr
  have hp : Valid M (B.T i n) := C.hit big hi hh hit.1
  have hq : Valid M (B.T j n) := C.hit big hj hh hit.2.1
  have low : 2997*(B.S*M) < 1000*(B.D*n) := (C.interval hh).1
  have high : 1000*(B.D*n) ≤ 2999*(B.S*M) := (C.interval hh).2
  let d := B.h j-B.h i
  obtain ⟨dl,du,dp,_⟩ := spread hi hj hit
  change 29999*B.S ≤ 10000*d at dl
  change 10000*d ≤ 80001*B.S at du
  change 0 < d at dp
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := B.diff i hi j hj (by have := hit.2.2.1; omega)
  let z := a*B.T i n
  have zeq : d*z = B.D*n + (B.u+B.h i) := by
    rw [← B.eqn i hi n,ha,Nat.mul_assoc]
  have next : z+1 = b*B.T j n := by
    apply Nat.eq_of_mul_eq_mul_left dp
    rw [Nat.mul_add,zeq,Nat.mul_one,← Nat.mul_assoc,← hb,B.eqn j hj]
    omega
  have loc : G38.loc B.D B.u (B.h i) d n = z := by
    unfold G38.loc
    rw [← zeq,Nat.mul_div_cancel_left _ dp]
  change d * G38.loc B.D B.u (B.h i) d n = _ ∧
    Raw M (B.c i/d) (B.c j/d) (G38.loc B.D B.u (B.h i) d n)
  rw [loc,ha,hb,Nat.mul_div_cancel_left _ dp,Nat.mul_div_cancel_left _ dp]
  refine ⟨zeq,?_,?_,B.T i n,B.T j n,hp,hq,rfl,next⟩
  · have cap := Nat.mul_le_mul_right z du
    rw [Nat.mul_assoc,Nat.mul_assoc,zeq] at cap
    apply Nat.lt_of_mul_lt_mul_left (a := B.S)
    rw [Nat.mul_left_comm B.S 29970 M,Nat.mul_left_comm B.S 80001 z]
    omega
  · have floor := Nat.mul_le_mul_right M dl
    rw [Nat.mul_assoc,Nat.mul_assoc] at floor
    have small := B.offset big hj
    apply Nat.le_of_mul_le_mul_left _ dp
    rw [next,← Nat.mul_assoc,← hb,B.eqn j hj]
    omega

/-- Different arguments give disjoint adjacent pairs, with the same two
multipliers at every argument. Thin these pairs using the bound above. -/
theorem fromLabels (big : Family.threshold (Family.exponent 4083 4079) ≤ M)
    (hi : i ∈ range B.k) (hj : j ∈ range B.k)
    (hits : ∀ n ∈ E, n ∈ pooled B M R ∧ eligible B n i j)
    (size : 3*((M:ℝ) / (log M)^(250*B.k)) < E.card)
    (power : (M:ℝ)^(0.999:ℝ) < (M:ℝ) / (log M)^(250*B.k)) :
    ∃ a b Y p, CommonSet M B.k a b Y p := by
  let d := B.h j-B.h i
  let z := G38.loc B.D B.u (B.h i) d
  have each (n) (hn : n ∈ E) :
      d*z n = B.D*n + (B.u+B.h i) ∧ Raw M (B.c i/d) (B.c j/d) (z n) :=
    location big hi hj (hits n hn).1 (hits n hn).2
  have jump (m) (hm : m ∈ E) (n) (hn : n ∈ E) (lt : m < n) : z m + 1 < z n := by
    have sep : 2*d < B.D := (spread hi hj (hits m hm).2).2.2.2
    have step := Nat.mul_le_mul_left B.D (Nat.succ_le_of_lt lt)
    rw [Nat.mul_succ] at step
    apply Nat.lt_of_mul_lt_mul_left (a := d)
    rw [Nat.mul_add,(each m hm).1,(each n hn).1,Nat.mul_one]
    omega
  have inj : Set.InjOn z ↑E := by
    intro m hm n hn eq
    rcases lt_trichotomy m n with lt|lt|lt
    · have := jump m hm n hn lt
      omega
    · exact lt
    · have := jump n hn m hm lt
      omega
  have cap (l) (hl : l ∈ range B.k) : (↑(B.c l/d):ℝ) < (log M)^(1/8:ℝ) :=
    lt_of_le_of_lt (Nat.cast_le.mpr (Nat.div_le_self ..)) (B.coeff big hl)
  refine ⟨B.c i/d,B.c j/d,select (Z:=E.image z) (by have := Forms.large big; omega)
    (by rwa [card_image_of_injOn inj]) power ⟨cap i hi,cap j hj⟩ ?_ ?_⟩
  · intro l hl r hr lr
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hl
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hr
    rcases lt_trichotomy m n with lt|lt|lt
    · exact jump m hm n hn lt
    · subst n
      exact False.elim (lt_irrefl _ lr)
    · have := jump n hn m hm lt
      omega
  · intro l hl
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hl
    exact (each m hm).2

#print axioms select
#print axioms spread
#print axioms location
#print axioms fromLabels
end Gap287.G41.Common
