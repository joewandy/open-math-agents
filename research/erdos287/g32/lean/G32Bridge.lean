import G32Core
import G32Moments
import G32Packets

namespace Gap287.G32
open Finset

/-- Arithmetic data at each sample point. The labels a and b index shifts.
    h gives their offsets and c the divisible cofactors.
    The assertions pertain to the hits H of the weighted moments themselves. -/
structure Geometry (M S D u : ℕ) (X : Finset ℕ) (H : Hits) (h c : ℕ → ℕ) : Prop where
  positive : 0 < S
  interval : ∀ n ∈ X, 98*(S*M) < 100*(D*n) ∧ 100*(D*n) ≤ 99*(S*M)
  shift : ∀ n ∈ X, ∀ i : Fin 7, ∀ a ∈ H n i, i.val*S ≤ h a ∧
    10000*h a < 10000*(i.val*S) + S ∧ 10000*(u+h a) < S*M
  hit : ∀ n ∈ X, ∀ i : Fin 7, ∀ a ∈ H n i,
    ∃ p : ℕ, GoodPrime M p ∧ D*n + (u+h a) = c a*p
  divides : ∀ n ∈ X, ∀ i j : Fin 7, i < j → ∀ a ∈ H n i, ∀ b ∈ H n j,
    (h b - h a) ∣ c a ∧ (h b - h a) ∣ c b

/-- Explicit interface to the analytic argument. -/
def SieveInput (M : ℕ) : Prop :=
  ∃ X w H T S D u h c, Moments X w H T ∧ Geometry M S D u X H h c

variable {M S D u n a b : ℕ} {X : Finset ℕ} {H : Hits} {h c : ℕ → ℕ} {i j : Fin 7}

theorem distance (g : Geometry M S D u X H h c) (hn : n ∈ X)
    (hij : i < j) (ha : a ∈ H n i) (hb : b ∈ H n j) :
    9999*S ≤ 10000*(h b - h a) ∧ 10000*(h b - h a) ≤ 60001*S := by
  obtain ⟨_,hi,_⟩ := g.shift n hn i a ha
  obtain ⟨lo,hi',_⟩ := g.shift n hn j b hb
  have sep := Nat.mul_le_mul_right S (Nat.succ_le_of_lt (Fin.lt_def.mp hij))
  rw [Nat.succ_mul] at sep
  have high := Nat.mul_le_mul_right S (show j.val ≤ 6 by omega)
  omega

/-- Divide both prime-hit equations by the same positive distance.
    No reduction to unrelated prime or label samples is used. -/
theorem crossPair (g : Geometry M S D u X H h c) (hn : n ∈ X)
    (hij : i < j) (ha : a ∈ H n i) (hb : b ∈ H n j) :
    Adjacent M := by
  let d := h b - h a
  obtain ⟨dl,du⟩ := distance g hn hij ha hb
  change 9999*S ≤ 10000*d at dl
  change 10000*d ≤ 60001*S at du
  have dp : 0 < d := by have := g.positive; omega
  obtain ⟨p,hp,ep⟩ := g.hit n hn i a ha
  obtain ⟨q,hq,eq⟩ := g.hit n hn j b hb
  obtain ⟨⟨v,hv⟩,⟨t,ht⟩⟩ := g.divides n hn i j hij a ha b hb
  let z := v*p
  have zeq : d*z = D*n + (u+h a) := by
    rw [ep,hv,Nat.mul_assoc]
  have next : z+1 = t*q := by
    apply Nat.eq_of_mul_eq_mul_left dp
    rw [Nat.mul_add,zeq,Nat.mul_one,← Nat.mul_assoc,← ht,← eq]
    omega
  have pd : p ∣ z := dvd_mul_left p v
  have qd : q ∣ z+1 := next.symm ▸ dvd_mul_left q t
  have ne : p ≠ q := by
    intro same
    rw [← same] at qd
    exact hp.1.not_dvd_one ((Nat.dvd_add_iff_right pd).mpr qd)
  obtain ⟨low,high⟩ := g.interval n hn
  refine ⟨z,p,q,?_,?_,ne,hp,hq,pd,qd⟩
  · have cap := Nat.mul_le_mul_right M du
    rw [Nat.mul_assoc,Nat.mul_assoc] at cap
    by_contra! bad
    have le := Nat.mul_le_mul_left d bad
    rw [Nat.mul_left_comm d 100 z,Nat.mul_left_comm d 16 M,zeq] at le
    omega
  · have floor := Nat.mul_le_mul_right M dl
    rw [Nat.mul_assoc,Nat.mul_assoc] at floor
    have small := (g.shift n hn j b hb).2.2
    apply Nat.le_of_mul_le_mul_left _ dp
    rw [next,← Nat.mul_assoc,← ht,← eq]
    omega

theorem sievePair (input : SieveInput M) : Adjacent M := by
  obtain ⟨X,w,H,T,S,D,u,h,c,m,g⟩ := input
  obtain ⟨n,hn,_,i,j,hij,⟨a,ha⟩,⟨b,hb⟩⟩ := twoGroups m
  exact crossPair g hn hij ha hb

/-- The scale is arbitrary. Its only role is to supply the sieve hypotheses.
    The second alternative in start imposes no restriction on the first term. -/
theorem gapFromSieve (scale : ℕ → Prop) (sieve : ∀ N, scale N → SieveInput N)
    (band : scale M) {k : ℕ} (hk : 2 ≤ k) (s : Fin k → ℕ)
    (mono : StrictMono s) (first : 1 < s ⟨0, by omega⟩)
    (one : (∑ i, 1 / (s i : ℝ)) = 1) (last : s ⟨k-1, by omega⟩ = M)
    (start : 100*s ⟨0, by omega⟩ ≤ 16*M ∨ ∃ r : ℕ, 0 < r ∧ M = 7*131^r) :
    ∃ i j : Fin k, j.val = i.val + 1 ∧ s i + 3 ≤ s j :=
  orderedGap hk s mono first one last (sievePair (sieve M band)) start

/-- The family consists of attainable maxima. Every starting value is covered
    at each of its members satisfying the explicit sieve input. -/
theorem familyFromSieve {r : ℕ} (hr : 0 < r) (input : SieveInput (7*131^r)) :
    (∃ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ), StrictMono s ∧
      1 < s ⟨0,by omega⟩ ∧ (∑ i, 1 / (s i : ℝ)) = 1 ∧ s ⟨k-1,by omega⟩ = 7*131^r) ∧
    (∀ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ), StrictMono s →
      1 < s ⟨0,by omega⟩ → (∑ i, 1 / (s i : ℝ)) = 1 → s ⟨k-1,by omega⟩ = 7*131^r →
      ∃ i j : Fin k, j.val = i.val + 1 ∧ s i + 3 ≤ s j) :=
  ⟨attainableList hr,fun _ hk s mono first one last =>
    orderedGap hk s mono first one last (sievePair input) (.inr ⟨r,hr,rfl⟩)⟩

#print axioms distance
#print axioms crossPair
#print axioms sievePair
#print axioms gapFromSieve
#print axioms familyFromSieve
end Gap287.G32
