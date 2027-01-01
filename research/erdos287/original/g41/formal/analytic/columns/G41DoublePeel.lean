import G41DoubleProject
import G41DoubleWave

/-! The small phase is removed at the original denominator L m, even
after dilation. The remaining product uses precisely the exterior phase
and the inner variable from the previously proved Bridge. -/
noncomputable section
namespace Gap287.G41.Double
open Finset MeasureTheory Erdos287 Erdos287.PairPrimeMoment Erdos287.RatioAverage
open scoped Classical SchwartzMap FourierTransform
attribute [local instance] lcmNeZero
set_option maxHeartbeats 1800000

open Gap287.G41.Projection

variable {D g l r : ℕ} {x y : Atom} {α : ℤ}

def peeledTerm (a : Active D x y g l r) (w : Window) (α h : ℤ) :=
  activeFrequency a w h * wave (-tiny (period x y) (g*l) h α)

def peeledSignal (w : Window) (D : ℕ) (W : ℝ) (α : ℤ) (x y : Atom) (g l r : ℕ) : ℂ :=
  if a : Active D x y g l r then
    ∑ h ∈ DIPoisson.finiteFrequencies ⌊W⌋₊, if h = 0 then 0 else peeledTerm a w α h
  else 0

def peeledMoving (w : Window) (D N : ℕ) (W : ℝ) (α : ℤ) (β : ℕ → ℂ) (x y : Atom) :=
  ∑ g ∈ Icc 1 D, ∑ l ∈ Icc 1 (N/g), ∑ r ∈ Icc 1 (N/g),
    β (g*l) * star (β (g*r)) * peeledSignal w D W α x y g l r

def physicalScale (w : Window) (x y : Atom) (h : ℤ) :=
  (period x y:ℂ)⁻¹ * (𝓕 w.ψ) ((h:ℝ)/period x y)

namespace Stripped
variable (z : Stripped x y α) (a : Active D x y g l r) (w : Window)

theorem inputValue (h : ℤ) :
    input (z.parameters a) (z.row a h) =
      ((h*(activeClass a:ℤ):ℤ):ℚ)/((g*period x y:ℕ):ℚ) -
        tiny (period x y) (g*l) h α := by
  rw [input,z.level]
  simp only [row,parameters,tiny,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
  ring

theorem waveProduct (lp : 0 < l) (h : ℤ) :
    peeledTerm a w α h = physicalScale w x y h *
      (wave (outside (z.base a h)) * wave (Bridge.inner (z.base a h) (z.line a h)
        (z.base a h).c (z.pivot a h))) := by
  let : NeZero g := ⟨a.gp.ne'⟩
  have e := waveSame (z.phase a lp h)
  rw [z.inputValue,sub_eq_add_neg,waveAdd,waveAdd] at e
  unfold peeledTerm activeFrequency physicalScale
  rw [waveChar,← e]
  ring

theorem projectedSignal (lp : 0 < l) (W : ℝ) :
    peeledSignal w D W α x y g l r =
      ∑ h ∈ DIPoisson.finiteFrequencies ⌊W⌋₊, if h = 0 then 0 else
        physicalScale w x y h * (wave (outside (z.base a h)) *
          wave (Bridge.inner (z.base a h) (z.line a h) (z.base a h).c (z.pivot a h))) := by
  rw [peeledSignal,dite_eq_left a]
  simp_rw [z.waveProduct a w lp]

#print axioms waveProduct
#print axioms projectedSignal
end Stripped
end Gap287.G41.Double
