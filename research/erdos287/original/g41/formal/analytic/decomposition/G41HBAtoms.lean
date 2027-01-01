import G41HBHits
import G41HBTargets
import G41HBCertificate

/-! A single set of arithmetic conditions supplies both first-square gates
and the two divisor-count fields of the layout. -/
noncomputable section
namespace Gap287.G41.HB.Shifts
open Finset Real Windows Gap287.G41.Double
open scoped Classical
set_option maxHeartbeats 2400000

universe s t
variable {I : Type s} {J : Type t} {f : Double.Family I J} {w : Double.Window}
  {b : Forms} {v S R x : ℝ} {D F H M U N i : ℕ} {β : ℕ → ℂ}

/-- Only labels actually present must have a certified complete moving modulus. -/
def Selected (b : Forms) (i : ℕ) (v : ℝ) (f : Double.Family I J) : Prop :=
  ∀ a ∈ f.outside, ∀ j ∈ f.inside a, Modulus b i v (f.atom a j).q (f.atom a j).c

theorem Selected.small (g : Selected b i v f) (h : Marked.Height b.k v) : Small v f :=
  fun _ ha _ hj => (g _ ha _ hj).price h

theorem Selected.inner (g : Selected b i v f) :
    ∀ a ∈ f.outside, ∀ j ∈ f.inside a, Modulus b i v (f.atom a j).r (f.atom a j).c :=
  fun _ ha _ hj => (g _ ha _ hj).dvd (dvd_mul_left _ _)

theorem Selected.targets (sel : Selected b i v f) (h : Marked.Height b.k v)
    (g : Layout w f D F H U (Rates.weights v) S R) : Targets g := by
  apply Shifts.targets (i:=i) h g _ (fun _ ha _ hj => (sel.inner _ ha _ hj).sq)
    (fun _ ha _ hj => (sel.inner _ ha _ hj).rank)
    (fun _ ha _ hj => (sel.inner _ ha _ hj).root)
  intro a ha j hj
  rw [← (g.valid a ha j hj).1]
  exact Nat.coprime_of_squarefree_mul (sel a ha j hj).sq

theorem Selected.hits (sel : Selected b i (log x) f) (h : Marked.Height b.k (log x))
    (xp : 0 < x) (hi : i ∈ range b.k) (z : Size x M U N) (mp : 1 ≤ (b.c i:ℝ)*M)
    (mult : ∀ a ∈ f.outside, ∀ r, (∑ j ∈ f.inside a, mark ((f.atom a j).r = r)) ≤
      allowance (log x)) :
    Hits (Rates.window mp) f N (Rates.weights (log x)) β :=
  Shifts.hits h xp hi z mp mult (fun _ ha _ hj => (sel.inner _ ha _ hj).sq)
    (fun _ ha _ hj => (sel.inner _ ha _ hj).rank)
    (fun _ ha _ hj => (sel.inner _ ha _ hj).root)

#print axioms Selected.small
#print axioms Selected.inner
#print axioms Selected.targets
#print axioms Selected.hits
end Gap287.G41.HB.Shifts
end
