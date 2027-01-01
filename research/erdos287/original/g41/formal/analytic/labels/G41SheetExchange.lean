import G41SheetRoster

noncomputable section G41DetectReplacements

/-! Exact slot recipes for nested selections. Both complements are
images of the actual inner support. Every selected label occurs, and
recombination only requires coprimality with the complement. -/
namespace Gap287.G41.Roster.Data
open Finset Double
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

variable {U V W L H : Type} {z : Data U V W L H}
  {i : Row U} {j : Col V W L H} {u v r a b : ℕ}

theorem replaceable (g : Squarefree (u * (a*r))) (h : Squarefree b)
    (c : b.Coprime (u*r)) : Squarefree (u * (b*r)) := by
  rw [mul_left_comm] at g ⊢
  exact Nat.squarefree_mul_iff.mpr ⟨c,h,(Nat.squarefree_mul_iff.mp g).2.2⟩

theorem available (hi : i ∈ z.outside) (hj : j ∈ z.inside i) : j ∈ z.seen :=
  mem_biUnion.mpr ⟨i,hi,hj⟩

def pair (j : Col V W L H) := (j.1,j.2.1)
def first (z : Data U V W L H) (x : V × W) := z.a.size x.1 * z.b.size x.2
def second (z : Data U V W L H) (x : W × L × H) := z.b.size x.1 * z.c.size x.2.1
def firstRest (z : Data U V W L H) (x : L × H) := z.c.size x.1*z.d x.2
def secondRest (z : Data U V W L H) (x : W × L × H) := z.second x*z.d x.2.2

theorem split₁ (z : Data U V W L H) (j : Col V W L H) :
    z.rest j = z.first (pair j) * z.firstRest j.2.2 := by
  simp only [rest,first,pair,firstRest,mul_assoc]

theorem split₂ (z : Data U V W L H) (j : Col V W L H) :
    z.rest j = z.a.size j.1 * z.secondRest j.2 := by
  simp only [rest,secondRest,second,mul_assoc]

theorem lead₁ {x : V × W} (hx : x ∈ z.seen.image pair) :
    x.1 ∈ z.a.set ∧ x.2 ∈ z.b.set ∧ Squarefree (z.first x) := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  obtain ⟨i,_,h⟩ := mem_biUnion.mp hj
  have w := (Nat.squarefree_mul_iff.mp (sq h)).2.2
  rw [split₁] at w
  exact ⟨(slots h).1,(slots h).2.1,(Nat.squarefree_mul_iff.mp w).2.1⟩

theorem lead₂ {x : V} (hx : x ∈ z.seen.image Prod.fst) :
    x ∈ z.a.set ∧ Squarefree (z.a.size x) := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  obtain ⟨i,_,h⟩ := mem_biUnion.mp hj
  have w := (Nat.squarefree_mul_iff.mp (sq h)).2.2
  rw [split₂] at w
  exact ⟨(slots h).1,(Nat.squarefree_mul_iff.mp w).2.1⟩

theorem exchange₁ (hj : j ∈ z.inside i) {x : V × W} (hx : x ∈ z.seen.image pair)
    (cop : (z.first x).Coprime (z.common i * z.firstRest j.2.2)) :
    (x.1,x.2,j.2.2) ∈ z.inside i := by
  have h := sq hj
  rw [split₁] at h
  obtain ⟨a,b,c⟩ := lead₁ hx
  obtain ⟨_,_,d,e⟩ := slots hj
  refine mem_filter.mpr ⟨mem_product.mpr ⟨a,mem_product.mpr ⟨b,mem_product.mpr ⟨d,e⟩⟩⟩,
    atRow (j:=j) hj,?_⟩
  rw [split₁]
  exact replaceable h c cop

theorem exchange₂ (hj : j ∈ z.inside i) {x : V} (hx : x ∈ z.seen.image Prod.fst)
    (cop : (z.a.size x).Coprime (z.common i * z.secondRest j.2)) :
    (x,j.2) ∈ z.inside i := by
  have h := sq hj
  rw [split₂] at h
  obtain ⟨a,c⟩ := lead₂ hx
  refine mem_filter.mpr ⟨mem_product.mpr ⟨a,(mem_product.mp (mem_filter.mp hj).1).2⟩,
    atRow (j:=j) hj,?_⟩
  rw [split₂]
  exact replaceable h c cop

theorem main₁ (z : Data U V W L H) (u : U) (j : Col V W L H) :
    z.main u j = z.s.size u * z.c.size j.2.2.1 * z.first (pair j) := by
  unfold main first pair
  dsimp
  ring

theorem main₂ (z : Data U V W L H) (u : U) (j : Col V W L H) :
    z.main u j = z.s.size u * z.second j.2 * z.a.size j.1 := by
  unfold main second
  ring

variable (z) (e : z.Sound)

def one : Recipe (z.family e) z.α (fun i => z.s.size i.1) (V × W) (L × H) where
  selected := z.seen.image pair
  remaining i := (z.inside i).image fun j => j.2.2
  chosen _ j := pair j
  fixed _ j := j.2.2
  a := z.first
  b _ y := z.c.size y.1
  d _ y := z.d y.2
  ρ x := z.a.wt x.1 * z.b.wt x.2
  fixedWeight _ y := z.c.wt y.1 * z.coeff y.2
  positive _ hx := Nat.pos_of_ne_zero (lead₁ hx).2.2.ne_zero
  mem _ hi j hj := ⟨mem_image_of_mem _ (available hi hj),mem_image_of_mem _ hj⟩
  unique := by
    intro i _ j _ k _ a b
    exact Prod.ext (Prod.mk.inj a).1 (Prod.ext (Prod.mk.inj a).2 b)
  replace := by
    intro i hi j hj x hx cp
    rw [(parts e hi hj).1] at cp
    exact ⟨_,exchange₁ hj hx cp,rfl,rfl⟩
  product := by
    intro i hi j hj
    exact (parts e hi hj).2.1.trans (z.split₁ j)
  weight := by
    intro i _ j _
    change z.innerWeight j = _
    unfold innerWeight pair
    dsimp
    ring
  main := by
    intro i hi j hj
    have a := e.main i hi j hj
    rw [main₁] at a
    rw [(parts e hi hj).2.2]
    exact a
  targets := by
    intro i hi j hj k hk e₀
    apply target e hi hj hk (congrArg Prod.snd e₀)
    · rw [main₁]
      exact dvd_mul_right _ _
    rw [e₀,main₁]
    exact dvd_mul_right _ _

def two : Recipe (z.family e) z.α (fun i => z.s.size i.1) V (W × L × H) where
  selected := z.seen.image Prod.fst
  remaining i := (z.inside i).image Prod.snd
  chosen _ j := j.1
  fixed _ j := j.2
  a := z.a.size
  b _ := z.second
  d _ y := z.d y.2.2
  ρ := z.a.wt
  fixedWeight _ y := z.b.wt y.1 * (z.c.wt y.2.1 * z.coeff y.2.2)
  positive _ hx := Nat.pos_of_ne_zero (lead₂ hx).2.ne_zero
  mem _ hi j hj := ⟨mem_image_of_mem _ (available hi hj),mem_image_of_mem _ hj⟩
  unique _ _ _ _ _ _ a b := Prod.ext a b
  replace := by
    intro i hi j hj x hx cp
    rw [(parts e hi hj).1] at cp
    exact ⟨_,exchange₂ hj hx cp,rfl,rfl⟩
  product := by
    intro i hi j hj
    exact (parts e hi hj).2.1.trans (z.split₂ j)
  weight := by
    intro i _ j _
    exact mul_comm _ _
  main := by
    intro i hi j hj
    have a := e.main i hi j hj
    rw [main₂] at a
    rw [(parts e hi hj).2.2]
    exact a
  targets := by
    intro i hi j hj k hk e₀
    apply target e hi hj hk (congrArg (fun x => x.2.2) e₀)
    · rw [main₂]
      exact dvd_mul_right _ _
    rw [e₀,main₂]
    exact dvd_mul_right _ _

def plans : Plans (z.family e) z.α (V × W) (L × H) V (W × L × H) where
  s i := z.s.size i.1
  q i := i.2.1
  left := z.one e
  right := z.two e
  shared _ hi _ hj := (parts e hi hj).1
  agree _ hi _ hj _ hk := agree e hi hj hk
  squarefree := by
    intro i hi j hj
    rw [value_eq e hi hj]
    exact sq hj

end Gap287.G41.Roster.Data
end G41DetectReplacements
