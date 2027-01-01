import G41HBShiftCount
import G41DoubleApplied

/-! Product and root interfaces for the actual hit hypothesis. Both are
uniform over the short coefficient, including the truncated coefficient. -/
noncomputable section
namespace Gap287.G41.HB.Shifts
open Finset Real Windows Gap287.G41.Double
open scoped Classical
set_option maxHeartbeats 2100000

universe s t
variable {I : Type s} {J : Type t} {f : Double.Family I J}
  {b : Forms} {x : ℝ} {M U N i : ℕ} {β : ℕ → ℂ}

theorem hits (h : Marked.Height b.k (log x)) (xp : 0 < x)
    (hi : i ∈ range b.k) (z : Size x M U N) (mp : 1 ≤ (b.c i:ℝ)*M)
    (mult : ∀ a ∈ f.outside, ∀ r, (∑ j ∈ f.inside a, mark ((f.atom a j).r = r)) ≤
      allowance (log x))
    (sq : ∀ a ∈ f.outside, ∀ j ∈ f.inside a, Squarefree (f.atom a j).r)
    (rank : ∀ a ∈ f.outside, ∀ j ∈ f.inside a,
      ((f.atom a j).r.primeFactors.card:ℝ) ≤ 2*(log x)^(0.03:ℝ))
    (root : ∀ a ∈ f.outside, ∀ j ∈ f.inside a, ∀ p ∈ (f.atom a j).r.primeFactors,
      ∃ t ∈ range b.k, (f.atom a j).c + b.h t ≡ b.h i [MOD p]) :
    Hits (Rates.window mp) f N (Rates.weights (log x)) β := by
  intro a ha u _ nz n hn _
  have e := majorRange (j:=Rates.order) (u:=u) h xp hi z mp nz hn
  apply e.byRoots h (f.inside a) (fun j => (f.atom a j).r) (fun j => (f.atom a j).c)
    (fun j => Hit (f.atom a j) u n) (mult a ha) (sq a ha) (rank a ha) (root a ha)
  intro j _ hit
  exact Nat.ModEq.of_dvd (show (f.atom a j).r ∣ (f.atom a j).q from dvd_mul_left _ _) hit

theorem hitsOfDivisors (h : Marked.Height b.k (log x)) (xp : 0 < x)
    (hi : i ∈ range b.k) (z : Size x M U N) (mp : 1 ≤ (b.c i:ℝ)*M)
    (mult : ∀ a ∈ f.outside, ∀ r, (∑ j ∈ f.inside a, mark ((f.atom a j).r = r)) ≤
      allowance (log x))
    (sq : ∀ a ∈ f.outside, ∀ j ∈ f.inside a, Squarefree (f.atom a j).r)
    (rank : ∀ a ∈ f.outside, ∀ j ∈ f.inside a,
      ((f.atom a j).r.primeFactors.card:ℝ) ≤ 2*(log x)^(0.03:ℝ))
    (div : ∀ a ∈ f.outside, ∀ j ∈ f.inside a, ∀ u n : ℕ, Range b i x (u*n) →
      Hit (f.atom a j) u n → (f.atom a j).r ∣ product b i (u*n)) :
    Hits (Rates.window mp) f N (Rates.weights (log x)) β := by
  intro a ha u _ nz n hn _
  have e := majorRange (j:=Rates.order) (u:=u) h xp hi z mp nz hn
  apply e.byDivisors h (f.inside a) (fun j => (f.atom a j).r)
    (fun j => Hit (f.atom a j) u n) (mult a ha)
  exact fun j hj hit => ⟨sq a ha j hj,rank a ha j hj,div a ha j hj u n e hit⟩

#print axioms hits
#print axioms hitsOfDivisors
end Gap287.G41.HB.Shifts
end
