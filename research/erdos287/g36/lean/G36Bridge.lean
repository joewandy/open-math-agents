import G36End
import G36Score

namespace Gap287.G36
open Finset

/-- On a common sample, each hit has an offset h and a cofactor b.
    The bounds on D*n, h and u+h are integer inequalities with denominators
    cleared. Divisibility is required only for hits in different groups. -/
structure Geometry (N S D u : ℕ) (X : Finset ℕ) (A : Hits) (h b : ℕ → ℕ) : Prop where
  positive : 0 < S
  interval : ∀ n ∈ X, 98*(S*N) < 100*(D*n) ∧ 100*(D*n) ≤ 99*(S*N)
  shift : ∀ n ∈ X, ∀ g : Fin 8, ∀ x ∈ A n g, g.val*S ≤ h x ∧
    10000*h x < 10000*(g.val*S) + S ∧ 10000*(u+h x) < S*N
  hit : ∀ n ∈ X, ∀ g : Fin 8, ∀ x ∈ A n g,
    ∃ p, G32.GoodPrime N p ∧ D*n + (u+h x) = b x * p
  divides : ∀ n ∈ X, ∀ i j : Fin 8, i < j → ∀ x ∈ A n i, ∀ y ∈ A n j,
    (h y - h x) ∣ b x ∧ (h y - h x) ∣ b y

/-- The conditional input for the assigned ceiling N. The analytic estimates
    and the arithmetic construction must refer to the very same hits. -/
def SieveInput (N : ℕ) : Prop :=
  ∃ X A F H W S D u h b, Moments X A F H W ∧ Geometry N S D u X A h b

variable {N S D u n x y : ℕ} {X : Finset ℕ} {A : Hits} {h b : ℕ → ℕ} {i j : Fin 8}

theorem distance (g : Geometry N S D u X A h b) (hn : n ∈ X)
    (hij : i < j) (hx : x ∈ A n i) (hy : y ∈ A n j) :
    9999*S ≤ 10000*(h y - h x) ∧ 10000*(h y - h x) ≤ 70001*S := by
  obtain ⟨_,hi,_⟩ := g.shift n hn i x hx
  obtain ⟨lo,hi',_⟩ := g.shift n hn j y hy
  have sep := Nat.mul_le_mul_right S (Nat.succ_le_of_lt (Fin.lt_def.mp hij))
  rw [Nat.succ_mul] at sep
  have high := Nat.mul_le_mul_right S (show j.val ≤ 7 by omega)
  omega

/-- Divide the two hit equations by the positive difference of the offsets.
    The resulting consecutive integers lie above 139*N/1000 and at most N.
    Their prime divisors force both omissions for every exact set at once. -/
theorem crossPair (g : Geometry N S D u X A h b) (hn : n ∈ X)
    (hij : i < j) (hx : x ∈ A n i) (hy : y ∈ A n j) :
    Pair N := by
  let d := h y - h x
  obtain ⟨dl,du⟩ := distance g hn hij hx hy
  change 9999*S ≤ 10000*d at dl
  change 10000*d ≤ 70001*S at du
  have dp : 0 < d := by have := g.positive; omega
  obtain ⟨p,hp,ep⟩ := g.hit n hn i x hx
  obtain ⟨q,hq,eq⟩ := g.hit n hn j y hy
  obtain ⟨⟨v,hv⟩,⟨t,ht⟩⟩ := g.divides n hn i j hij x hx y hy
  let z := v*p
  have zeq : d*z = D*n + (u+h x) := by rw [ep,hv,Nat.mul_assoc]
  have next : z+1 = t*q := by
    apply Nat.eq_of_mul_eq_mul_left dp
    rw [Nat.mul_add,zeq,Nat.mul_one,← Nat.mul_assoc,← ht,← eq]
    omega
  have pd : p ∣ z := dvd_mul_left p v
  have qd : q ∣ z+1 := next.symm ▸ dvd_mul_left q t
  obtain ⟨low,high⟩ := g.interval n hn
  refine ⟨z,?_,?_,fun _ sub one =>
    ⟨G32.excluded hp sub one pd,G32.excluded hq sub one qd⟩⟩
  · have cap := Nat.mul_le_mul_right N du
    rw [Nat.mul_assoc,Nat.mul_assoc] at cap
    by_contra! bad
    have le := Nat.mul_le_mul_left d bad
    rw [Nat.mul_left_comm d 1000 z,Nat.mul_left_comm d 139 N,zeq] at le
    omega
  · have floor := Nat.mul_le_mul_right N dl
    rw [Nat.mul_assoc,Nat.mul_assoc] at floor
    have small := (g.shift n hn j y hy).2.2
    apply Nat.le_of_mul_le_mul_left _ dp
    rw [next,← Nat.mul_assoc,← ht,← eq]
    omega

theorem pairFromSieve {N : ℕ} (h : SieveInput N) : Pair N := by
  obtain ⟨X,A,F,H,W,S,D,u,a,b,m,g⟩ := h
  obtain ⟨n,hn,i,j,hij,⟨x,hx⟩,⟨y,hy⟩⟩ := twoGroups m
  exact crossPair g hn hij hx hy

#print axioms distance
#print axioms crossPair
#print axioms pairFromSieve
end Gap287.G36
