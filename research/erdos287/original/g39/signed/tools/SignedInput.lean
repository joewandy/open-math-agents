import Erdos287.ClassicalDI.CorrectedBound.ClassicalSource
import Physical

/- The exact signed window used in the private proof, with the physical kernel.
   No claim about prime distribution is encoded here. -/
namespace Gap287.Signed
noncomputable section
open Erdos287 Erdos287.PairPrimeMoment Erdos287.ClassicalDI.CorrectedBound
open Finset
open scoped SchwartzMap FourierTransform Classical
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

def win (X : ℝ) : Finset ℕ :=
  (Icc 1 ⌊2 * X⌋₊).filter (fun n => X ≤ (n : ℝ))

def posWin (X : ℝ) : Finset ℕ+ := (win X).subtype (0 < ·)

def signed (neg : Bool) (n : ℕ) : ℤ := if neg then -(n : ℤ) else n

theorem term_eq (D C : ℝ) (u v c : ℕ+) (w h : ℤ) :
    term D C u v c w h =
    typeISecondMixedFrequency (DICutoff.schwartzPhi DICutoff.order)
      (DICutoff.schwartzPhi DICutoff.order) D C u v c w h := by
  rw [typeISecondMixedFrequency_eq]
  rfl

def block (D C P T U V : ℝ) (negH negW : Bool) (B : ℕ → ℕ → ℤ → ℂ) : ℂ :=
  ∑ u ∈ posWin U, ∑ v ∈ posWin V, ∑ h ∈ win P, ∑ w ∈ win T,
    B u v (signed negW w) *
      ∑ c ∈ (Icc (1 : ℕ) ⌈5 * C⌉₊).subtype (0 < ·),
        term D C u v c (signed negW w) (signed negH h)

theorem block_eq (D C P T U V : ℝ) (negH negW : Bool) (B : ℕ → ℕ → ℤ → ℂ) :
    block D C P T U V negH negW B = sharedShortJointSignedBlock D C P T U V negH negW B := by
  unfold block sharedShortJointSignedBlock typeISecondFixedSignedBlock
  refine sum_congr rfl fun u _ => ?_
  refine sum_congr rfl fun v _ => ?_
  refine sum_congr rfl fun h _ => ?_
  refine sum_congr rfl fun w _ => ?_
  refine congrArg (fun a : ℂ => B u v (signed negW w) * a) ?_
  refine sum_congr rfl fun c _ => ?_
  exact term_eq D C u v c (signed negW w) (signed negH h)

/-- This estimate includes every integer in each signed window.
    In particular there is no prime or squarefree condition on the modulus. -/
theorem signed_estimate {U V D C P T Y F : ℝ}
    (hU : 1 < U) (hV : 1 ≤ V) (hD : 0 < D) (hC : 0 < C)
    (hP : 1 ≤ P) (hT : 0 < T) (hY : 100 * Real.exp 6 ≤ Y)
    (hscale : Y = V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * T)))
    (hPL : P ≤ U * V) (hTL : T ≤ U * V)
    (negH negW : Bool) (B : ℕ → ℕ → ℤ → ℂ) (hF : 1 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F) :
    ‖block D C P T U V negH negW B‖ ^ 2 ≤
      (2 : ℝ) ^ ((2 : ℝ) ^ (10 ^ 24 : ℕ)) * F *
      (U * V) ^ (5 * ((1 : ℝ) / 10 ^ 15)) * (1 + Real.log (2 * Y)) ^ 2 *
      (C * D * U ^ 2 * V ^ 2 + C ^ 2 * D * U * V * Real.sqrt V) *
      ∑ u ∈ posWin U, ∑ v ∈ posWin V, ∑ w ∈ (win T).image (signed negW),
        ‖B u v w‖ ^ 2 := by
  rw [block_eq]
  exact physical_signed_classical_square hU hV hD hC hP hT hY hscale hPL hTL negH negW B hF hdiv

#print axioms Erdos287.ClassicalDI.CorrectedBound.physical_signed_classical_square
#print axioms term_eq
#print axioms block_eq
#print axioms signed_estimate
end
end Gap287.Signed
