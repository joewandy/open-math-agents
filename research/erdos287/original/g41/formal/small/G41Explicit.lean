import G41Small

/-! Fix the root set and coefficients explicitly. Every auxiliary prime
in these sums belongs to the shorter polynomial range, even though the
sieve in which the prime occurs permits a larger short block. -/
noncomputable section
namespace Gap287.G41.Short
open Finset Roots Rounding Gap287.G41.Polynomial
open scoped Classical
set_option maxHeartbeats 2400000

def supportSet (a : Main.Data) (i j : ℕ) := joins (family a.b.k a.v a.R {i,j})

def coefficient (a : Main.Data) (i j : ℕ) :=
  convolution (family a.b.k a.v a.R {i,j}) (coeff a.b.k a.v a.R {i,j})

variable {a : Main.Data} {b : Forms} {i j v M : ℕ}

theorem expansion (s : Setup.Genuine b v)
    (big : Family.threshold (Family.exponent 4083 4079) ≤ M)
    (hi : i ∈ range b.k) (hj : j ∈ range b.k) (ne : i ≠ j) :
    let a := Progression.data M s
    Expansion a v i j (supportSet a i j) (coefficient a i j) := by
  intro a
  let X := family a.b.k a.v a.R {i,j}
  have vp : 0 < a.v := Length.logPower b big
  have el : 19 < Real.log (a.b.k:ℝ) := by linarith only [(Rate.logs a.b.size).1]
  have sub : ∀ m ∈ rows a.b.k a.v a.R none, support m ⊆ Rosser.short (Setup.Z a.b.k) v a.v :=
    fun _ hm => shortSupport s vp (Progression.actual s M).1 hm
  exact ⟨fun _ ha => joinedValid sub ha,fun A _ => magnitude vp el a.R {i,j} X A,
    sampleEquation s sub i j,modelEquation sub hi hj ne⟩

private lemma piece {A : Assignment} (h : A ∈ family a.b.k a.v a.R {i,j})
    {x : ℕ × ℕ} (hx : x ∈ A) : Real.log (x.1:ℝ) ≤ Rate.cut a.v := by
  obtain ⟨m,hm,ha⟩ := mem_biUnion.mp h
  have incl : A ⊆ graph m := (mem_powerset.mp ha).trans (filter_subset _ _)
  have pr := (inRange (rowSquarefree hm) (incl hx)).1
  obtain ⟨pp,z,d⟩ := (mem_support (rowSquarefree hm)).mp pr
  have om : m z ∈ ordinary a.v := by simpa using rowAt hm z
  obtain ⟨pos,up⟩ := ordinaryBound om
  exact (Real.log_le_log (Nat.cast_pos.mpr pp.pos)
    (Nat.cast_le.mpr (Nat.le_of_dvd pos d))).trans up

theorem tight {A : Assignment} (h : A ∈ supportSet a i j) {x : ℕ × ℕ} (hx : x ∈ A) :
    Real.log (x.1:ℝ) ≤ 0.00000000000001*a.v := by
  obtain ⟨_,L,hl,D,hd,rfl⟩ := joinSpec h
  rw [show 0.00000000000001*a.v = Rate.cut a.v by unfold Rate.cut;ring]
  exact (mem_union.mp hx).elim (piece (a:=a) hl) (piece (a:=a) hd)

#print axioms expansion
#print axioms tight
end Gap287.G41.Short
