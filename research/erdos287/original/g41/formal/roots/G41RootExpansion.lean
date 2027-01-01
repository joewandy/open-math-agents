import G41RootSample
import G41RootModel

/-! The same collected coefficients expand both the short polynomial
square at any integer and its two-mark mean at every forced hit set. -/
noncomputable section
namespace Gap287.G41.Roots
open Finset Rounding Gap287.G41.Polynomial
open scoped Classical
set_option maxHeartbeats 2600000

variable {a : Main.Data} {b : Forms} {v M i j : ℕ}

theorem modelEquation
    (sub : ∀ m ∈ rows a.b.k a.v a.R none, support m ⊆ Rosser.short (Setup.Z a.b.k) v a.v)
    (hi : i ∈ a.test.labels) (hj : j ∈ a.test.labels) (ne : i ≠ j) (H : Finset ℕ) :
    Tilt.hitModel a.b.k a.v a.R {i,j} H = ∑ A ∈ joins (family a.b.k a.v a.R {i,j}),
      convolution (family a.b.k a.v a.R {i,j}) (coeff a.b.k a.v a.R {i,j}) A * mean A H := by
  have se : ({i,j} : Finset ℕ) ⊆ range a.b.k := insert_subset hi (singleton_subset_iff.mpr hj)
  have ec : ({i,j} : Finset ℕ).card = 2 := by simp [ne]
  have large := rough a.b v a.v
  rw [← modelAverage se ec large sub H,funext (rawSquare a.b.k a.v a.R {i,j}),averageSum]
  apply sum_congr rfl
  intro A ha
  have h := joinedValid sub ha
  rw [averageSignal se ec large h.inj h.mem]

theorem expand (s : Setup.Genuine b v)
    (big : Family.threshold (Family.exponent 4083 4079) ≤ M)
    (hi : i ∈ range b.k) (hj : j ∈ range b.k) (ne : i ≠ j) :
    ∃ S c, Expansion (Progression.data M s) v i j S c := by
  let a := Progression.data M s
  let X := family a.b.k a.v a.R {i,j}
  have vp : 0 < a.v := Length.logPower b big
  have el : 19 < Real.log (a.b.k:ℝ) := by linarith only [(Rate.logs a.b.size).1]
  have sub : ∀ m ∈ rows a.b.k a.v a.R none, support m ⊆ Rosser.short (Setup.Z a.b.k) v a.v :=
    fun _ hm => shortSupport s vp (Progression.actual s M).1 hm
  refine ⟨joins X,convolution X (coeff a.b.k a.v a.R {i,j}),?_⟩
  exact ⟨fun _ ha => joinedValid sub ha,fun A _ => magnitude vp el a.R {i,j} X A,
    sampleEquation s sub i j,modelEquation sub hi hj ne⟩

#print axioms modelEquation
#print axioms expand
end Gap287.G41.Roots
