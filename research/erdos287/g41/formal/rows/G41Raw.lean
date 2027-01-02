import G41Main
import G41Size

/-! Moment input on the actual integer progression. The count uses all prime labels,
and every selected representative is at the same argument as its hit. -/
namespace Gap287.G41.Forms
open Finset
open scoped Classical
set_option maxHeartbeats 1800000

variable (b : Forms) {M i j n : ℕ}

noncomputable def representative (n j : ℕ) :=
  if e : b.count n j ≠ 0 then Classical.choose (b.label e) else 0

noncomputable def a (n j : ℕ) := b.h (b.representative n j)
noncomputable def factor (n j : ℕ) := b.c (b.representative n j)

theorem selected (e : b.count n j ≠ 0) :
    b.representative n j ∈ range b.k ∧ b.g (b.representative n j) = j ∧
      (b.T (b.representative n j) n).Prime := by
  rw [representative,dif_pos e]
  exact Classical.choose_spec (b.label e)

theorem geometry (big : Family.threshold (Family.exponent 4083 4079) ≤ M) :
    Geometry M b.S b.D b.u (b.sample M) b.count b.a b.factor := by
  refine ⟨b.sp, fun _ h => b.interval h, ?_, ?_, ?_⟩
  · intro n _ j _ e
    obtain ⟨ix,group,_⟩ := b.selected e
    have p := b.shift _ ix
    rw [group] at p
    exact ⟨p.1,p.2,b.offset big ix⟩
  · intro n hn j _ e
    obtain ⟨ix,_,hp⟩ := b.selected e
    exact ⟨_, (b.hit big ix hn hp).1,(b.eqn _ ix n).symm⟩
  · intro n _ i _ ei j _ ej apart _
    obtain ⟨ix,gi,_⟩ := b.selected ei
    obtain ⟨jx,gj,_⟩ := b.selected ej
    exact b.diff _ ix _ jx (by rw [gi,gj]; omega)

/-- The six analytic estimates for this single class. The common scalar w can
be instantiated by the exact normalization 1/(N₀ I^k), with no rounding. -/
structure Inputs (b : Forms) (M : ℕ) (R Q : ℕ → ℝ) (w t : ℝ) : Prop where
  weight : 0 ≤ w
  rate : 35 ≤ t
  mass : ∑ n ∈ b.sample M, w * R n ^ 2 ≤ 1.00001
  hit : 0.99999*t ≤ ∑ n ∈ b.sample M, w * R n ^ 2 * ∑ g ∈ range 11, b.count n g
  sq : ∑ n ∈ b.sample M, w * R n ^ 2 * (∑ g ∈ range 11, b.count n g ^ 2) ≤
    1.00001*t + 3.398*t^2/11
  cross : ∑ n ∈ b.sample M, w * R n * Q n ≤ 0.00001*t
  extra : ∑ n ∈ b.sample M, w * Q n ^ 2 ≤ 0.47401*t + 0.00001*t^2
  mixed : 0.47399*t - 0.00001*t^2 ≤
    ∑ n ∈ b.sample M, w * R n * Q n * ∑ g ∈ range 11, b.count n g

variable {b} {R Q : ℕ → ℝ} {w t : ℝ}

theorem occupied (m : b.Inputs M R Q w t) :
    ∃ n ∈ b.sample M, ∃ i ∈ range 11, b.count n i ≠ 0 ∧
    ∃ j ∈ range 11, b.count n j ≠ 0 ∧ i+3 ≤ j ∧ j ≤ i+8 :=
  separated (w := fun _ => w) (fun _ _ => m.weight) m.rate m.mass m.hit m.sq
    m.cross m.extra m.mixed

/-- Keep the sharp location and the supporting labels. -/
theorem witness (big : Family.threshold (Family.exponent 4083 4079) ≤ M)
    (m : b.Inputs M R Q w t) :
    ∃ n ∈ b.sample M, ∃ i ∈ range b.k, ∃ j ∈ range b.k,
      (b.T i n).Prime ∧ (b.T j n).Prime ∧
      ∃ z, 29970*M < 80001*z ∧ z+1 ≤ M ∧ b.T i n ∣ z ∧ b.T j n ∣ z+1 := by
  obtain ⟨n,hn,i,hi,fi,j,hj,fj,lo,up⟩ := occupied m
  obtain ⟨ix,_,pi⟩ := b.selected fi
  obtain ⟨jx,_,pj⟩ := b.selected fj
  have g := b.geometry big
  let d := b.a n j - b.a n i
  obtain ⟨dl,du⟩ := distance g hn hi fi hj fj lo up
  change 29999*b.S ≤ 10000*d at dl
  change 10000*d ≤ 80001*b.S at du
  have dp : 0 < d := by have := b.sp; omega
  obtain ⟨⟨v,hv⟩,⟨s,hs⟩⟩ := g.divides n hn i hi fi j hj fj lo up
  let p := b.T (b.representative n i) n
  let q := b.T (b.representative n j) n
  have ep : b.D*n + (b.u+b.a n i) = b.factor n i * p := (b.eqn _ ix n).symm
  have eq : b.D*n + (b.u+b.a n j) = b.factor n j * q := (b.eqn _ jx n).symm
  let z := v*p
  have zeq : d*z = b.D*n + (b.u+b.a n i) := by rw [ep,hv,Nat.mul_assoc]
  have next : z+1 = s*q := by
    apply Nat.eq_of_mul_eq_mul_left dp
    rw [Nat.mul_add,zeq,Nat.mul_one,← Nat.mul_assoc,← hs,← eq]
    omega
  obtain ⟨low,high⟩ := g.interval n hn
  refine ⟨n,hn,_,ix,_,jx,pi,pj,z,?_,?_,dvd_mul_left p v, next.symm ▸ dvd_mul_left q s⟩
  · have cap := Nat.mul_le_mul_right z du
    rw [Nat.mul_assoc,Nat.mul_assoc,zeq] at cap
    by_contra! bad
    have conflict := Nat.mul_le_mul_left b.S bad
    rw [Nat.mul_left_comm b.S 29970 M, Nat.mul_left_comm b.S 80001 z] at conflict
    omega
  · have floor := Nat.mul_le_mul_right M dl
    rw [Nat.mul_assoc,Nat.mul_assoc] at floor
    have small := (g.shift n hn j hj fj).2.2
    apply Nat.le_of_mul_le_mul_left _ dp
    rw [next,← Nat.mul_assoc,← hs,← eq]
    omega

theorem allStarts (big : Family.threshold (Family.exponent 4083 4079) ≤ M)
    (m : b.Inputs M R Q w t) :
    (∃ z, 29970*M < 80001*z ∧ z+1 ≤ M ∧ G33.Omitted M z) ∧ G33.Safe M := by
  obtain ⟨n,hn,_,hi,_,hj,pi,pj,z,lo,top,left,right⟩ := witness big m
  have missing : G33.Omitted M z := fun _ sub one =>
    ⟨G32.excluded (b.hit big hi hn pi).1 sub one left,
     G32.excluded (b.hit big hj hn pj).1 sub one right⟩
  exact ⟨⟨z,lo,top,missing⟩,G33.saved missing (by omega : z ≤ M) le_rfl (by omega)⟩

/-- Includes every prescribed index in the new range without an extra size premise. -/
theorem assigned {a : ℕ} (ha : 8191 ≤ a) (m : b.Inputs (Family.maximum a) R Q w t) :
    G33.Safe (Family.maximum a) :=
  (allStarts ((Family.current a).mpr ha) m).2

#print axioms selected
#print axioms geometry
#print axioms occupied
#print axioms witness
#print axioms allStarts
#print axioms assigned
end Gap287.G41.Forms
