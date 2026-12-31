import G38End
import G38Score
import Mathlib.Tactic.Ring

namespace Gap287.G38
open Finset
set_option maxHeartbeats 1800000

/-- R is the reciprocal of the relative length of the sample.
    D is the spacing of the progression before division. -/
structure Geometry (M R S D u : ℕ) (X : Finset ℕ) (H : Hits)
    (g : Groups) (h b : ℕ → ℕ) : Prop where
  precision : 2000 ≤ R
  positive : 0 < S
  separation : 8*S < D
  interval : ∀ n ∈ X, R*(S*M) < R*(D*n) + 4*(S*M) ∧ R*(D*n)+3*(S*M) ≤ R*(S*M)
  shift : ∀ n ∈ X, ∀ x ∈ H n, R*((g x).val*S) ≤ R*(h x) ∧
    R*(h x) < R*((g x).val*S) + S ∧ R*(u+h x) < S*M
  hit : ∀ n ∈ X, ∀ x ∈ H n, ∃ p, G32.GoodPrime M p ∧ D*n + (u+h x) = b x * p
  divides : ∀ n ∈ X, ∀ x ∈ H n, ∀ y ∈ H n, g x < g y →
    (h y - h x) ∣ b x ∧ (h y - h x) ∣ b y

def SieveInput (M R B : ℕ) : Prop :=
  ∃ X L H g w T S D u h b, Moments X L H g w T B ∧ Geometry M R S D u X H g h b

/-- Both cofactors are fixed before z varies. -/
def Site (M R a b z : ℕ) : Prop :=
  R*M < 3*R*z+5*M ∧ 332*M < 1000*z ∧ z+1 ≤ M ∧
  (∃ p q, G32.GoodPrime M p ∧ G32.GoodPrime M q ∧ z = a*p ∧ z+1 = b*q) ∧
  ∀ A : Finset ℕ, A ⊆ Icc 2 M → mass A = 1 → z ∉ A ∧ z+1 ∉ A

def Many (M R B : ℕ) : Prop :=
  ∃ (a b : ℕ) (Z : Finset ℕ), B < Z.card ∧
    (∀ x ∈ Z, ∀ y ∈ Z, x < y → x+1 < y) ∧ ∀ z ∈ Z, Site M R a b z

variable {M R S D u n x y d z B : ℕ} {X : Finset ℕ} {H : Hits}
  {g : Groups} {h b : ℕ → ℕ}

theorem distance (geo : Geometry M R S D u X H g h b) (hn : n ∈ X)
    (hx : x ∈ H n) (hy : y ∈ H n) (lt : g x < g y) (hd : d = h y - h x) :
    0 < d ∧ 2*d < D ∧ R*S ≤ R*d + S ∧ R*d ≤ 3*(R*S) + S := by
  obtain ⟨_,hi,_⟩ := geo.shift n hn x hx
  obtain ⟨lo,hi',_⟩ := geo.shift n hn y hy
  have sep := Nat.mul_le_mul_left R (Nat.mul_le_mul_right S (Nat.succ_le_of_lt (Fin.lt_def.mp lt)))
  rw [Nat.succ_mul,Nat.mul_add] at sep
  have high := Nat.mul_le_mul_left R (Nat.mul_le_mul_right S (show (g y).val ≤ 3 by omega))
  rw [Nat.mul_left_comm R 3] at high
  have big := Nat.mul_le_mul_right S geo.precision
  have ss := geo.positive
  have eq : R*d = R*(h y) - R*(h x) := by rw [hd,Nat.mul_sub]
  have dp : 0 < R*d := by omega
  have lt4 : d < 4*S := by
    apply Nat.lt_of_mul_lt_mul_left (a := R)
    rw [Nat.mul_left_comm R 4]
    omega
  have ds := geo.separation
  exact ⟨Nat.pos_of_mul_pos_left dp,by omega,by omega,by omega⟩

theorem position (geo : Geometry M R S D u X H g h b) (hn : n ∈ X)
    (hx : x ∈ H n) (hy : y ∈ H n) (lt : g x < g y) (hd : d = h y - h x)
    (hz : d*z = D*n+(u+h x)) :
    R*M < 3*R*z+5*M ∧ 332*M < 1000*z ∧ z+1 ≤ M := by
  obtain ⟨dp,_,low,high⟩ := distance geo hn hx hy lt hd
  obtain ⟨lo,hi⟩ := geo.interval n hn
  have small := (geo.shift n hn y hy).2.2
  have next : d*(z+1) = D*n+(u+h y) := by rw [Nat.mul_add,hz,Nat.mul_one]; omega
  have last : z+1 ≤ M := by
    have bound := Nat.mul_le_mul_right M low
    rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc] at bound
    apply Nat.le_of_mul_le_mul_left _ dp
    apply Nat.le_of_mul_le_mul_left _ (show 0 < R by have := geo.precision; omega)
    rw [next,Nat.mul_add]
    omega
  have first : R*M < 3*R*z+5*M := by
    have bound := Nat.mul_le_mul_right z high
    rw [Nat.mul_assoc,Nat.add_mul,Nat.mul_assoc 3,Nat.mul_assoc R S,hz,Nat.mul_add R (D*n)] at bound
    have sz := Nat.mul_le_mul_left S (show z ≤ M by omega)
    apply Nat.lt_of_mul_lt_mul_left (a := S)
    rw [Nat.mul_add,Nat.mul_left_comm S R,Nat.mul_left_comm S 5,
        Nat.mul_assoc 3 R z,Nat.mul_left_comm S 3,Nat.mul_left_comm S R z]
    omega
  refine ⟨first,?_,last⟩
  have hR := Nat.mul_le_mul_right M geo.precision
  by_contra! bad
  have hs := Nat.mul_le_mul_left R bad
  rw [Nat.mul_left_comm R 1000,Nat.mul_left_comm R 332] at hs
  rw [Nat.mul_assoc 3] at first
  omega

def loc (D u h d n : ℕ) := (D*n + (u+h))/d

theorem crossPair (geo : Geometry M R S D u X H g h b) (hn : n ∈ X)
    (hx : x ∈ H n) (hy : y ∈ H n) (lt : g x < g y) (hd : d = h y - h x) :
    d * loc D u (h x) d n = D*n + (u+h x) ∧
    Site M R (b x/d) (b y/d) (loc D u (h x) d n) := by
  obtain ⟨dp,_⟩ := distance geo hn hx hy lt hd
  obtain ⟨p,hp,ep⟩ := geo.hit n hn x hx
  obtain ⟨q,hq,eq⟩ := geo.hit n hn y hy
  obtain ⟨⟨v,hv⟩,⟨t,ht⟩⟩ := geo.divides n hn x hx y hy lt
  rw [← hd] at hv ht
  have zeq : d*(v*p) = D*n + (u+h x) := by rw [ep,hv,Nat.mul_assoc]
  have next : v*p+1 = t*q := by
    apply Nat.eq_of_mul_eq_mul_left dp
    rw [Nat.mul_add,zeq,Nat.mul_one,← Nat.mul_assoc,← ht,← eq]
    omega
  have eqz : loc D u (h x) d n = v*p := by
    unfold loc
    rw [← zeq,Nat.mul_div_cancel_left _ dp]
  rw [eqz,hv,ht,Nat.mul_div_cancel_left _ dp,Nat.mul_div_cancel_left _ dp]
  obtain ⟨a,c,f⟩ := position geo hn hx hy lt hd zeq
  refine ⟨zeq,a,c,f,⟨p,q,hp,hq,rfl,next⟩,fun _ sub one => ?_⟩
  rw [next]
  exact ⟨G32.excluded hp sub one (dvd_mul_left p v),G32.excluded hq sub one (dvd_mul_left q t)⟩
theorem manyFromEdge (geo : Geometry M R S D u X H g h b)
    (E : Finset ℕ) (big : B < E.card) (lt : g x < g y)
    (hits : ∀ n ∈ E, n ∈ X ∧ x ∈ H n ∧ y ∈ H n) : Many M R B := by
  let d := h y - h x
  let z := loc D u (h x) d
  have each (n : ℕ) (hn : n ∈ E) :
      d * z n = D*n + (u+h x) ∧ Site M R (b x/d) (b y/d) (z n) := by
    obtain ⟨a,c,f⟩ := hits n hn
    exact crossPair geo a c f lt rfl
  have jump (i : ℕ) (hi : i ∈ E) (j : ℕ) (hj : j ∈ E) (ij : i < j) : z i+1 < z j := by
    obtain ⟨a,c,f⟩ := hits i hi
    have bound : 2*d < D := (distance geo a c f lt rfl).2.1
    have sep := Nat.mul_le_mul_left D (Nat.succ_le_of_lt ij)
    rw [Nat.mul_succ] at sep
    apply Nat.lt_of_mul_lt_mul_left (a := d)
    rw [Nat.mul_add,(each i hi).1,(each j hj).1,Nat.mul_one]
    omega
  have inj : Set.InjOn z ↑E := by
    intro i hi j hj eq
    rcases lt_trichotomy i j with a|a|a
    · have := jump i hi j hj a
      omega
    · exact a
    · have := jump j hj i hi a
      omega
  refine ⟨b x/d,b y/d,E.image z,by rwa [card_image_of_injOn inj],?_,?_⟩
  · intro l hl r hr lr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hl
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hr
    rcases lt_trichotomy i j with a|a|a
    · exact jump i hi j hj a
    · subst j
      exact False.elim (lt_irrefl _ lr)
    · have := jump j hj i hi a
      omega
  · intro r hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    exact (each i hi).2

theorem manyFromSieve (sample : SieveInput M R B) : Many M R B := by
  obtain ⟨X,L,H,g,w,T,S,D,u,h,b,m,geo⟩ := sample
  obtain ⟨⟨i,j⟩,_,big⟩ := frequentPair m
  let E := fibre X H g (i,j)
  have hits (n : ℕ) (hn : n ∈ E) : n ∈ X ∧ i ∈ H n ∧ j ∈ H n ∧ g i ≠ g j := by
    obtain ⟨a,c,f⟩ := mem_filter.mp hn
    exact ⟨a,(mem_product.mp c).1,(mem_product.mp c).2,f⟩
  obtain ⟨n,hn⟩ := card_pos.mp (Nat.zero_le B |>.trans_lt big)
  rcases lt_or_gt_of_ne (hits n hn).2.2.2 with a|a
  · exact manyFromEdge geo E big a (fun r hr =>
      ⟨(hits r hr).1,(hits r hr).2.1,(hits r hr).2.2.1⟩)
  · exact manyFromEdge geo E big a (fun r hr =>
      ⟨(hits r hr).1,(hits r hr).2.2.1,(hits r hr).2.1⟩)

theorem pairFromSieve (sample : SieveInput M R B) : Pair M := by
  obtain ⟨a,b,Z,big,_,each⟩ := manyFromSieve sample
  obtain ⟨z,hz⟩ := card_pos.mp (Nat.zero_le B |>.trans_lt big)
  obtain ⟨_,pos,last,_,avoid⟩ := each z hz
  exact ⟨z,pos,last,avoid⟩

#print axioms distance
#print axioms position
#print axioms crossPair
#print axioms manyFromEdge
#print axioms manyFromSieve
#print axioms pairFromSieve
end Gap287.G38
