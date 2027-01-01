import G41DoubleLayout

/-! Construct the two actual-term multiplicity hypotheses from ordinary
bounds on truncated divisors and projected root classes. No restriction is
made on how two different labels select their roots. -/
noncomputable section
namespace Gap287.G41.Double
open Finset MeasureTheory Erdos287 Erdos287.PairPrimeMoment Erdos287.RatioAverage
open scoped Classical SchwartzMap FourierTransform
attribute [local instance] lcmNeZero
set_option maxHeartbeats 1800000

universe u v
variable {I : Type u} {J : Type v} {w : Window} {f : Family I J}
  {D F H U N Rc : ℕ} {P S R B ε κ : ℝ} {β γ : ℕ → ℂ}

def restricted (f : Family I J) (i : I) (d : ℕ) : Finset J :=
  (f.inside i).filter fun j => d ∣ (f.atom i j).r

def projected (f : Family I J) (i : I) (d : ℕ) :=
  (restricted f i d).image fun j => (f.atom i j).c % d

def candidates (U : ℕ) (P : ℝ) (u : ℕ) :=
  (guard U P).filter fun r => r ∣ u

namespace Layout
variable (g : Layout w f D F H U P S R)
include g

theorem targetsOfProjection
    (disjoint : ∀ i ∈ f.outside, ∀ j ∈ f.inside i, (g.shared i).Coprime (f.atom i j).r)
    (proj : ∀ i ∈ f.outside, ∀ d ∈ Icc 1 U, ((projected f i d).card:ℝ) ≤ P) :
    Targets g := by
  intro i hi d hd
  let q := g.shared i*d
  let r := fun j => (f.atom i j).c % q
  let T := (restricted f i d).image r
  have red {j : J} : r j ≡ (f.atom i j).c [MOD q] := Nat.mod_mod _ _
  have sd : g.shared i ∣ q := dvd_mul_right _ _
  have dd : d ∣ q := dvd_mul_left _ _
  have on {t : ℕ} (ht : t ∈ T) : t ≡ g.base i [MOD g.shared i] := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    exact (Nat.ModEq.of_dvd sd red).trans (g.valid _ hi _ (mem_filter.mp hj).1).2
  refine ⟨T,?_,?_,?_⟩
  · apply le_trans _ (proj i hi d hd)
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun t => t % d)
    · intro t ht
      obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
      exact mem_image.mpr ⟨j,hj,(Nat.ModEq.of_dvd dd red).symm⟩
    intro t ht u hu e
    have z : (g.shared i).Coprime d := by
      obtain ⟨j,hj,-⟩ := mem_image.mp ht
      exact (disjoint _ hi _ (mem_filter.mp hj).1).of_dvd_right (mem_filter.mp hj).2
    have eq := (Nat.modEq_and_modEq_iff_modEq_mul z).mp ⟨(on ht).trans (on hu).symm,e⟩
    obtain ⟨j,-,rfl⟩ := mem_image.mp ht
    obtain ⟨k,-,rfl⟩ := mem_image.mp hu
    change r j % q = r k % q at eq
    simpa only [r,Nat.mod_mod] using eq
  · intro t ht
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    obtain ⟨hj,dj⟩ := mem_filter.mp hj
    have dv : q ∣ (f.atom i j).q := by
      rw [Atom.q,(g.valid _ hi _ hj).1]
      exact Nat.mul_dvd_mul_left _ dj
    have z := ((f.atom i j).unit.of_dvd_right dv).symm
    rw [Nat.Coprime,Nat.gcd_rec] at z
    exact z
  intro j hj dj
  exact ⟨r j,mem_image_of_mem r (mem_filter.mpr ⟨hj,dj⟩),red.symm⟩

theorem hitsOfDivisors (test : I → ℕ → ℕ) {K Z : ℝ}
    (kp : 0 ≤ K) (fit : K*Z ≤ P)
    (mult : ∀ i ∈ f.outside, ∀ r ∈ guard U P,
      (∑ j ∈ f.inside i, mark ((f.atom i j).r = r)) ≤ K)
    (div : ∀ i ∈ f.outside, ∀ j ∈ f.inside i, ∀ u n,
      Hit (f.atom i j) u n → (f.atom i j).r ∣ test i (u*n))
    (count : ∀ i ∈ f.outside, ∀ u ∈ Icc 0 w.Y, w.ψ u ≠ 0 →
      ∀ n ∈ Icc 1 N, β n ≠ 0 → ((candidates U P (test i (u*n))).card:ℝ) ≤ Z) :
    Hits w f N P β := by
  intro i hi u hu ψ n hn b
  calc
    _ ≤ ∑ j ∈ f.inside i, mark ((f.atom i j).r ∣ test i (u*n)) :=
      sum_le_sum fun j hj => markImp (div _ hi _ hj _ _)
    _ ≤ K * ∑ r ∈ guard U P, mark (r ∣ test i (u*n)) :=
      sumMapped _ (fun j => (f.atom i j).r) (fun r => mark (r ∣ test i (u*n)))
        (fun _ hj => g.guarded hi hj) (fun _ _ => mark0 _) (mult _ hi)
    _ ≤ _ := by
      rw [marks]
      exact (mul_le_mul_of_nonneg_left (count _ hi _ hu ψ _ hn b) kp).trans fit

theorem energy {α : I → ℕ → ℂ} {L : ℝ} (lp : 0 ≤ L)
    (bound : ∀ i ∈ f.outside, (∑ u ∈ Icc 0 w.Y, ‖α i u‖ ^ 2) ≤ w.M*L) :
    f.energy w α ≤ w.M*S*(P*L) := by
  have mp := w.mp
  exact (sumCap g.outer (by positivity) bound).trans_eq (by ring)

#print axioms targetsOfProjection
#print axioms hitsOfDivisors
#print axioms energy
end Layout
end Gap287.G41.Double
