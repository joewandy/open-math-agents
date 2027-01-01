import G41Local

/-! The short square under two-root avoidance. A partner hit forces every
untested owner at that prime to take its blank value. -/
noncomputable section
namespace Gap287.G41.Tilt
open Finset Rounding
set_option maxHeartbeats 2400000

def hitModel (k : ℕ) (V : ℝ) (R : ℕ) (E H : Finset ℕ) : ℝ :=
  ∑ m ∈ Polynomial.rows k V R none, ∑ n ∈ Polynomial.rows k V R none,
    rowWeight V none m * rowWeight V none n *
      ∏ p ∈ support m ∪ support n,
        if p ∈ H then Local.factor p (owner m p) * Local.factor p (owner n p)
        else Local.joint E p (owner m p) (owner n p)

theorem empty (k : ℕ) (V : ℝ) (R : ℕ) (E : Finset ℕ) :
    hitModel k V R E ∅ = Local.model k V R E none none := by
  simp only [hitModel,Local.model,notMem_empty,if_false]

#print axioms empty
end Gap287.G41.Tilt
