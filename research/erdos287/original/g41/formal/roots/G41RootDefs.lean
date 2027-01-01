import G41Progression
import G41TiltModel
import G41Partner

/-! A monomial prescribes one untested label at each of a finite set of
primes. The same real coefficients are used on integers and in the model. -/
noncomputable section
namespace Gap287.G41.Roots
open Finset

abbrev Assignment := Finset (ℕ × ℕ)

def actual (a : Main.Data) (A : Assignment) (t : ℕ) :=
  ∏ x ∈ A, if x.1 ∣ a.b.T x.2 t then (1:ℝ) else 0

def mean (A : Assignment) (H : Finset ℕ) :=
  ∏ x ∈ A, if x.1 ∈ H then (0:ℝ) else 1/((x.1:ℝ)-2)

structure Valid (a : Main.Data) (v i j : ℕ) (A : Assignment) : Prop where
  inj : Set.InjOn Prod.fst (↑A : Set (ℕ × ℕ))
  mem : ∀ x ∈ A, x.1 ∈ Rosser.short (Setup.Z a.b.k) v a.v ∧ x.2 ∈ a.test.labels \ {i,j}
  size : ((∏ x ∈ A, x.1 : ℕ):ℝ) ≤ Real.exp (0.025*a.v)

structure Expansion (a : Main.Data) (v i j : ℕ) (S : Finset Assignment)
    (c : Assignment → ℝ) : Prop where
  valid : ∀ A ∈ S, Valid a v i j A
  bound : ∀ A ∈ S, |c A| ≤ ((2:ℝ)^A.card)^2*(1+a.v)^(2*a.b.k)
  sample : ∀ t, (a.unmarked {i,j} t)^2 = ∑ A ∈ S, c A * actual a A t
  model : ∀ H, Tilt.hitModel a.b.k a.v a.R {i,j} H = ∑ A ∈ S, c A * mean A H

theorem Valid.pr {a : Main.Data} {v i j : ℕ} {A : Assignment} (h : Valid a v i j A) :
    ∀ x ∈ A, Nat.Prime x.1 := fun x hx => (Rosser.blockSpec.mp (h.mem x hx).1).1

#print axioms Valid.pr
end Gap287.G41.Roots
