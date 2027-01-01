import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Independent coordinates for the two product cuts. Coordinate weights
already include their reciprocal factors. Long positions can have a lower
cut in the original box and a larger range for the repetition bound. -/
noncomputable section
namespace Gap287.G41.Truncation
open Finset Real
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def mass (s : ι → Finset ℕ) (w : ι → ℕ → ℝ) (i : ι) := ∑ m ∈ s i, w i m

def total (s : ι → Finset ℕ) (w : ι → ℕ → ℝ) := ∏ i, mass s w i

def weight (w : ι → ℕ → ℝ) (x : ι → ℕ) := ∏ i, w i (x i)

def fits (V : ℝ) (L : Finset ι) (x : ι → ℕ) :=
  ((∏ i ∈ L, x i : ℕ) : ℝ) ≤ exp (0.0125*V)

def kept (s : ι → Finset ℕ) (V : ℝ) (L A : Finset ι) :=
  (Fintype.piFinset s).filter fun x =>
    Squarefree (∏ i, x i) ∧ fits V L x ∧ fits V A x

def retained (s : ι → Finset ℕ) (w : ι → ℕ → ℝ) (V : ℝ) (L A : Finset ι) :=
  ∑ x ∈ kept s V L A, weight w x

structure Support (s : ι → Finset ℕ) (w : ι → ℕ → ℝ) (R Z : ℕ) : Prop where
  pos : ∀ i, ∀ m ∈ s i, 0 < m
  cop : ∀ i, ∀ m ∈ s i, m.Coprime R
  nn : ∀ i, ∀ m ∈ s i, 0 ≤ w i m
  zp : 0 < Z
  wheel : ∀ p, Nat.Prime p → p ≤ Z → p ∣ R

structure Majorant (s t : ι → Finset ℕ) (w g : ι → ℕ → ℝ) : Prop where
  sub : ∀ i, s i ⊆ t i
  le : ∀ i, ∀ m ∈ s i, w i m ≤ g i m
  nn : ∀ i, ∀ m ∈ t i, 0 ≤ g i m
  divide : ∀ i (d m : ℕ), 0 < d → d*m ∈ t i → m ∈ t i ∧ (d:ℝ)*g i (d*m) ≤ g i m

structure Cut (s : ι → Finset ℕ) (V : ℝ) (O L : Finset ι) : Prop where
  shared : O ⊆ L
  marks : (L \ O).card ≤ 4
  short : ∀ i ∈ L \ O, ∀ m ∈ s i, log (m:ℝ) ≤ V / 10^14

structure Moments (s : ι → Finset ℕ) (w : ι → ℕ → ℝ) (O : Finset ι)
    (k : ℕ) (V h : ℝ) (μ σ₂ : ι → ℝ) : Prop where
  vp : 0 < V
  first : ∀ i ∈ O, (∑ m ∈ s i, w i m * log (m:ℝ)) = mass s w i * μ i
  second : ∀ i ∈ O, (∑ m ∈ s i, w i m * log (m:ℝ)^2) ≤ mass s w i * σ₂ i
  average : (∑ i ∈ O, μ i) ≤ 0.0124901*V
  spread : (∑ i ∈ O, σ₂ i) ≤ 1.01*k*h*(V / 10^14)
  height : (k:ℝ)*h ≤ 0.000005*V

theorem member {s : ι → Finset ℕ} {V : ℝ} {L A : Finset ι} {x : ι → ℕ} :
    x ∈ kept s V L A ↔ (∀ i, x i ∈ s i) ∧
      Squarefree (∏ i, x i) ∧ fits V L x ∧ fits V A x := by
  rw [kept,mem_filter,Fintype.mem_piFinset]

#print axioms member
end Gap287.G41.Truncation
