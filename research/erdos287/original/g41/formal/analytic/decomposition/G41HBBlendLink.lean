import G41HBBlend
import G41HBPacked
import G41ClassicalEntry

/-! Convert the same family calculus to the two distinct packing targets.
The smooth target uses a common label type. The dilated target permits
its outer and inner label types to vary with every piece. -/
noncomputable section
namespace Gap287.G41.HB.Blend
open Finset Real
open scoped Classical
set_option maxHeartbeats 2400000

variable {ι : Type} {x y C l u : ℝ} {M U N B F : ℕ} {c a : ZMod F} {K : ℕ → ℝ}

abbrev interval (x y : ℝ) (m n : ℕ) := y < ((m*n:ℕ):ℝ) ∧ ((m*n:ℕ):ℝ) < x

abbrev SmoothSpan (ι : Type) (x y : ℝ) (G : ℕ → ℂ) (C : ℝ) :=
  Span (fun p : Smooth.Block ι => p.Valid (log x))
    (fun p m n => p.kernel (m*n)) (interval x y) G C

abbrev DilatedSpan (x : ℝ) (B M U N : ℕ) (c a : ZMod F) (G : ℕ → ℂ) (C : ℝ) :=
  Span (Dilated.Ready x F N ((B:ℝ)*M))
    (fun p m n => p.f.labelled p.fixedWeight ((B*m)*n))
    (Dilated.Matches x B M U N c a) G C

theorem smooth (s : SmoothSpan ι x y (fun n => (K n:ℂ)) C)
    (cost : C ≤ Smooth.loss (log x)) : Smooth.Packed x y K := by
  obtain ⟨κ,T,z,p,b,h,e⟩ := s
  refine ⟨ι,κ,T,z,p,h,b.trans cost,?_⟩
  intro n lo hi
  have m : interval x y n 1 := by simpa only [interval,mul_one] using And.intro lo hi
  simpa only [mul_one] using e n 1 m

theorem dilated (s : ∀ M U N, Windows.Size x M U N → log N/log x ∈ Set.Icc l u →
    ∀ a : ZMod F, IsUnit a → DilatedSpan x B M U N c a (fun n => (K n:ℂ)) C)
    (cost : C ≤ exp ((log x)^(0.036:ℝ))) :
    Dilated.Packed x c K B l u := by
  intro M U N size nu r hr
  exact (s M U N size nu r hr).mono cost

#print axioms smooth
#print axioms dilated
end Gap287.G41.HB.Blend
end
