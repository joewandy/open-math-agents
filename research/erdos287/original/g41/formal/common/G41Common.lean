import G41Density
import G41Select

/-! Common-set theorem, conditional at this stage on the uniform six
inequalities, the wheel density and a fourth bound on the short polynomial. -/
namespace Gap287.G41.Common
open Finset Real
set_option maxHeartbeats 1700000

variable {M k a b : ℕ} {R Y : Finset ℕ} {P Q : ℕ → ℝ} {p : ℕ → ℕ} {I t : ℝ}

/-- All 2|Y| primes are different. -/
theorem CommonSet.primeCount (h : CommonSet M k a b Y p) :
    ((sites Y).image p).card = 2*Y.card ∧
    ∀ q ∈ (sites Y).image p, q.Prime ∧ (M:ℝ)^(0.99:ℝ) < q := by
  constructor
  · rw [card_image_of_injOn h.distinct]
    have disj : Disjoint Y (Y.image (fun z => z+1)) := by
      apply disjoint_left.mpr
      intro z hz hr
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hr
      exact (lt_irrefl _) (h.separated y hy _ hz (Nat.lt_succ_self y))
    unfold sites
    rw [card_union_of_disjoint disj,card_image_of_injective _ (fun _ _ e => Nat.add_right_cancel e)]
    omega
  · intro q hq
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hq
    exact ⟨(h.good z hz).1.1,(h.good z hz).2.1⟩

theorem common (B : Forms) (big : Family.threshold (Family.exponent 4083 4079) ≤ M)
    (wp : 0 < B.W) (classes : 1 / (B.k:ℝ)^(12*B.k) ≤ (R.card:ℝ) / B.W)
    (ip : 1 ≤ I) (ht : 35 ≤ t)
    (mom : ∀ r ∈ R, Six B M r P Q (1 / (classSize B M * I^B.k)) t)
    (four : ∀ r ∈ R, ∑ n ∈ sampleAt B M r, P n^4 ≤
      2 * classSize B M * (1+log (lengthScale B M))^(240*B.k)) :
    ∃ a b Y p, CommonSet M B.k a b Y p := by
  obtain ⟨_,hi,_,hj,_,size,hits⟩ := frequent B big wp classes ip ht mom four
  exact fromLabels big hi hj hits size (advertisedPower B big)

/-- All quantifiers use one family chosen before the tested list. -/
def Conclusion (M k : ℕ) : Prop :=
  ∃ (a b : ℕ) (Y : Finset ℕ) (p : ℕ → ℕ),
    CommonSet M k a b Y p ∧
    ((sites Y).image p).card = 2*Y.card ∧
    (∀ A : Finset ℕ, A ⊆ Icc 2 M → mass A = 1 → ∀ z ∈ Y, z ∉ A ∧ z+1 ∉ A) ∧
    (∀ (A : Finset ℕ) (_ : A ⊆ Icc 2 M) (last : M ∈ A),
      (80001 * A.min' ⟨M,last⟩ ≤ 29970*M ∨ 0.99 ≤ mass A) →
      Y.card ≤ (gaps A M last).card + (largeFactors M (denominator A)).card) ∧
    (∀ (A : Finset ℕ) (_ : A ⊆ Icc 2 M) (last : M ∈ A),
      mass A = 1 → Y ⊆ gaps A M last) ∧
    (∀ (m : ℕ) (hm : 0 < m) (s : Fin m → ℕ), StrictMono s → 1 < s ⟨0,hm⟩ →
      s ⟨m-1,by omega⟩ = M → 0.99 ≤ ∑ i, 1 / (s i:ℝ) →
      (∀ i j : Fin m, j.val = i.val+1 → s j ≤ s i+2) →
      0.99 * (M:ℝ)^(0.999:ℝ) * log M < log (∑ i, (1:ℚ) / s i).den)

theorem consequences (h : CommonSet M k a b Y p) (big : 10000 ≤ M) : Conclusion M k := by
  refine ⟨a,b,Y,p,h,h.primeCount.1,fun _ sub one => h.omitted sub one,?_,
    fun _ sub last one => h.allInside big sub last one,fun _ hm s => h.orderedLog big hm s⟩
  intro A sub last low
  exact low.elim (h.charge sub last) (h.chargeOfMass big sub last)

theorem fromMoments (B : Forms) (big : Family.threshold (Family.exponent 4083 4079) ≤ M)
    (wp : 0 < B.W) (classes : 1 / (B.k:ℝ)^(12*B.k) ≤ (R.card:ℝ) / B.W)
    (ip : 1 ≤ I) (ht : 35 ≤ t)
    (mom : ∀ r ∈ R, Six B M r P Q (1 / (classSize B M * I^B.k)) t)
    (four : ∀ r ∈ R, ∑ n ∈ sampleAt B M r, P n^4 ≤
      2 * classSize B M * (1+log (lengthScale B M))^(240*B.k)) :
    Conclusion M B.k := by
  obtain ⟨_,_,_,_,h⟩ := common B big wp classes ip ht mom four
  exact consequences h (Forms.large big).le

#print axioms CommonSet.primeCount
#print axioms common
#print axioms consequences
#print axioms fromMoments
end Gap287.G41.Common
