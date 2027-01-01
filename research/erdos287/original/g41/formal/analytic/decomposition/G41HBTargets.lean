import G41HBTargetCount
import G41DoubleSupport
import G41DoubleRates

/-! Projection and divisor gates for a family of actual labels. The order
of the labels is immaterial. The shared part of each modulus is retained
in the two-column period. -/
noncomputable section
namespace Gap287.G41.HB.Shifts
open Finset Real Gap287.G41.Double
open scoped Classical
set_option maxHeartbeats 2300000

universe s t
variable {I : Type s} {J : Type t} {f : Double.Family I J}
  {w : Double.Window} {D F H U k i : ℕ} {b : Forms} {v S R : ℝ}

theorem targets (h : Marked.Height b.k v)
    (g : Layout w f D F H U (Rates.weights v) S R)
    (cop : ∀ a ∈ f.outside, ∀ j ∈ f.inside a, (g.shared a).Coprime (f.atom a j).r)
    (sq : ∀ a ∈ f.outside, ∀ j ∈ f.inside a, Squarefree (f.atom a j).r)
    (rank : ∀ a ∈ f.outside, ∀ j ∈ f.inside a,
      ((f.atom a j).r.primeFactors.card:ℝ) ≤ 2*v^(0.03:ℝ))
    (root : ∀ a ∈ f.outside, ∀ j ∈ f.inside a, ∀ p ∈ (f.atom a j).r.primeFactors,
      ∃ t ∈ range b.k, (f.atom a j).c + b.h t ≡ b.h i [MOD p]) :
    Targets g := by
  apply g.targetsOfProjection cop
  intro a ha d hd
  exact projectedCount h (mem_Icc.mp hd).1 (f.inside a) (fun j => (f.atom a j).r)
    (fun j => (f.atom a j).c) (sq a ha) (rank a ha) (root a ha)

def Small (v : ℝ) (f : Double.Family I J) :=
  ∀ a ∈ f.outside, ∀ j ∈ f.inside a, ((f.atom a j).q.divisors.card:ℝ) ≤ cost v

theorem cap (h : Marked.Height k v) (s : Small v f) :
    ∀ a ∈ f.outside, ∀ j ∈ f.inside a, ((f.atom a j).q.divisors.card:ℝ) ≤ Rates.weights v :=
  fun _ ha _ hj => (s _ ha _ hj).trans ((costAllowance h).trans (allowFit h))

theorem periods (h : Marked.Height k v) (s : Small v f) :
    ∀ t ∈ f.indices, ((period (f.fst t) (f.snd t)).divisors.card:ℝ) ≤ Rates.weights v := by
  intro t ht
  obtain ⟨ha,hj,hl⟩ := f.mem.mp ht
  exact lcmCost h (f.fst t).qp (f.snd t).qp (s _ ha _ hj) (s _ ha _ hl)

theorem Small.ofRank (h : Marked.Height k v)
    (sq : ∀ a ∈ f.outside, ∀ j ∈ f.inside a, Squarefree (f.atom a j).q)
    (rank : ∀ a ∈ f.outside, ∀ j ∈ f.inside a,
      ((f.atom a j).q.primeFactors.card:ℝ) ≤ 2*v^(0.03:ℝ)) : Small v f :=
  fun _ ha _ hj => costOfRank h (sq _ ha _ hj) (rank _ ha _ hj)

theorem Small.ofParts (h : Marked.Height k v)
    (ss : ∀ a ∈ f.outside, ∀ j ∈ f.inside a, Squarefree (f.atom a j).s)
    (sr : ∀ a ∈ f.outside, ∀ j ∈ f.inside a, Squarefree (f.atom a j).r)
    (rs : ∀ a ∈ f.outside, ∀ j ∈ f.inside a,
      ((f.atom a j).s.primeFactors.card:ℝ) ≤ 2*v^(0.03:ℝ))
    (rr : ∀ a ∈ f.outside, ∀ j ∈ f.inside a,
      ((f.atom a j).r.primeFactors.card:ℝ) ≤ 2*v^(0.03:ℝ)) : Small v f :=
  fun _ ha _ hj => costOfParts h (ss _ ha _ hj) (sr _ ha _ hj) (rs _ ha _ hj) (rr _ ha _ hj)

theorem Small.ofDvd (h : Marked.Height k v)
    (ext : ∀ a ∈ f.outside, ∀ j ∈ f.inside a, ∃ q : ℕ,
      0 < q ∧ ¬ Large.exceptional v q ∧ (f.atom a j).q ∣ q) : Small v f := by
  intro a ha j hj
  obtain ⟨_,qp,nz,d⟩ := ext a ha j hj
  exact costOfDvd h qp nz d

#print axioms targets
#print axioms cap
#print axioms periods
#print axioms Small.ofRank
#print axioms Small.ofParts
#print axioms Small.ofDvd
end Gap287.G41.HB.Shifts
end
