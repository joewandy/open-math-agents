import G35Score
import G33Count

namespace Gap287.G35
open Finset

/-- Every occupied group supplies a site at the same parameter n.
    The function f will be the prime count. We need only its zero set here. -/
structure Geometry (N S D u : ℕ) (X : Finset ℕ) (f : ℕ → ℕ → ℝ)
    (a c : ℕ → ℕ → ℕ) : Prop where
  positive : 0 < S
  interval : ∀ n ∈ X, 2997*(S*N) < 1000*(D*n) ∧ 1000*(D*n) ≤ 2999*(S*N)
  shift : ∀ n ∈ X, ∀ g ∈ range 11, f n g ≠ 0 → g*S ≤ a n g ∧
    10000*a n g < 10000*(g*S) + S ∧ 10000*(u+a n g) < S*N
  hit : ∀ n ∈ X, ∀ g ∈ range 11, f n g ≠ 0 →
    ∃ p, G32.GoodPrime N p ∧ D*n + (u+a n g) = c n g * p
  divides : ∀ n ∈ X, ∀ i ∈ range 11, f n i ≠ 0 → ∀ j ∈ range 11, f n j ≠ 0 →
    i+3 ≤ j → j ≤ i+8 → (a n j - a n i) ∣ c n i ∧ (a n j - a n i) ∣ c n j

variable {N S D u n : ℕ} {X : Finset ℕ} {f : ℕ → ℕ → ℝ} {a c : ℕ → ℕ → ℕ} {i j : ℕ}

theorem distance (g : Geometry N S D u X f a c) (hn : n ∈ X)
    (ih : i ∈ range 11) (fi : f n i ≠ 0) (jh : j ∈ range 11) (fj : f n j ≠ 0)
    (lo : i+3 ≤ j) (hi : j ≤ i+8) :
    29999*S ≤ 10000*(a n j - a n i) ∧ 10000*(a n j - a n i) ≤ 80001*S := by
  obtain ⟨il,iu,_⟩ := g.shift n hn i ih fi
  obtain ⟨jl,ju,_⟩ := g.shift n hn j jh fj
  have l := Nat.mul_le_mul_right S lo
  have h := Nat.mul_le_mul_right S hi
  rw [Nat.add_mul] at l h
  omega

theorem crossPair (g : Geometry N S D u X f a c) (hn : n ∈ X)
    (ih : i ∈ range 11) (fi : f n i ≠ 0) (jh : j ∈ range 11) (fj : f n j ≠ 0)
    (lo : i+3 ≤ j) (hi : j ≤ i+8) :
    ∃ z : ℕ, 1000*N ≤ 2718*z ∧ z+1 ≤ N ∧ G33.Omitted N z := by
  let d := a n j - a n i
  obtain ⟨dl,du⟩ := distance g hn ih fi jh fj lo hi
  change 29999*S ≤ 10000*d at dl
  change 10000*d ≤ 80001*S at du
  have dp : 0 < d := by have := g.positive; omega
  obtain ⟨p,hp,ep⟩ := g.hit n hn i ih fi
  obtain ⟨q,hq,eq⟩ := g.hit n hn j jh fj
  obtain ⟨⟨v,hv⟩,⟨t,ht⟩⟩ := g.divides n hn i ih fi j jh fj lo hi
  let z := v*p
  have zeq : d*z = D*n + (u+a n i) := by rw [ep,hv,Nat.mul_assoc]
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
    apply Nat.le_of_mul_le_mul_left _ dp
    rw [Nat.mul_left_comm d 1000 N,Nat.mul_left_comm d 2718 z,zeq]
    omega
  · have floor := Nat.mul_le_mul_right N dl
    rw [Nat.mul_assoc,Nat.mul_assoc] at floor
    have small := (g.shift n hn j jh fj).2.2
    apply Nat.le_of_mul_le_mul_left _ dp
    rw [next,← Nat.mul_assoc,← ht,← eq]
    omega

/-- No restriction on the first entry of the list. The arithmetic geometry
and the moment inequalities must describe the same collection of hits. -/
theorem uniform {w P Q : ℕ → ℝ} {t : ℝ} (g : Geometry N S D u X f a c)
    (hn : ∀ n ∈ X, 0 ≤ w n) (ht : 36.7 ≤ t)
    (mass : ∑ n ∈ X, w n * P n ^ 2 ≤ 1.00001)
    (hit : 0.99999*t ≤ ∑ n ∈ X, w n * P n ^ 2 * ∑ i ∈ range 11, f n i)
    (sq : ∑ n ∈ X, w n * P n ^ 2 * (∑ i ∈ range 11, f n i ^ 2) ≤
          1.00001*t + 3.4141*t^2/11)
    (cross : ∑ n ∈ X, w n * P n * Q n ≤ 0.00001*t)
    (extra : ∑ n ∈ X, w n * Q n ^ 2 ≤ 0.48001*t + 0.00001*t^2)
    (mixed : 0.47999*t - 0.00001*t^2 ≤
       ∑ n ∈ X, w n * P n * Q n * ∑ i ∈ range 11, f n i) :
    G33.Safe N := by
  obtain ⟨n,nh,_,ih,fi,_,jh,fj,lo,hi⟩ := separated hn ht mass hit sq cross extra mixed
  obtain ⟨z,bound,cap,absent⟩ := crossPair g nh ih fi jh fj lo hi
  exact G33.saved absent (by omega : z ≤ N) le_rfl bound

#print axioms distance
#print axioms crossPair
#print axioms uniform
end Gap287.G35
