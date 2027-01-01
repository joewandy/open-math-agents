import G41ClassicalIntegral
import Assemble

/-! The original G39 signed physical sum. The coefficient array occurring
in the remaining trace hypothesis is the one in its joint dictionary.
The cap E may be replaced with the exact physical energy throughout. -/

noncomputable section
namespace Gap287.G41.ClassicalTransfer

open Erdos287 Erdos287.PairPrimeMoment Erdos287.ClassicalDI.CorrectedBound
open Erdos287.DIAverage Erdos287.DIMellin Finset
open Gap287.Signed

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
attribute [local irreducible] DICutoff.order

def array (U V : ℝ) (negW : Bool) (B : Table) : coprimeDyadicPairs U V → ℕ → ℂ :=
  sharedShortJointSignedCoefficient (U := U) (V := V) negW B

theorem array_apply {U V : ℝ} (negW : Bool) (B : Table) (q : coprimeDyadicPairs U V) (n : ℕ) :
    array U V negW B q n = B q.val.val.1 q.val.val.2 (signed negW n) := rfl

theorem array_energy (U V T : ℝ) (negW : Bool) (B : Table) :
    columnEnergy T (array U V negW B) ≤ energy T U V negW B :=
  jointSignedCoefficient_energy_le U V T negW B

theorem signed_block {U V D C P T R F E H : ℝ}
    (hU : 1 < U) (hV : 1 ≤ V) (hD : 0 < D) (hC : 0 < C)
    (hP : 1 ≤ P) (hT : 0 < T) (hY : 100 * Real.exp 6 ≤ height U V C P T)
    (hW : 1 ≤ U * V / T * R) (hF : 1 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F)
    (negH negW : Bool) (B : Table)
    (hE : energy T U V negW B ≤ E) (hH : 0 ≤ H)
    (ht : TraceControl T (U * V / T * R) H (array U V negW B)) :
    ‖block D C P T U V negH negW B‖ ≤ fixedSourceCost 0 (2 * V * C / D) P *
      signedPrice U V D C P T (height U V C P T) R F E H (Bool.xor negH negW) := by
  rw [block_eq, sharedShort_joint_signed_dictionary]
  exact full_switch hU hV hD hC hP hT hY rfl hW hF hdiv negH (Bool.xor negH negW)
    (array U V negW B) ((array_energy U V T negW B).trans hE) hH ht

def windowPrice (U V D C T R F E H P : ℝ) : ℝ :=
  fixedSourceCost 0 (2 * V * C / D) P *
    max (signedPrice U V D C P T (height U V C P T) R F E H false)
      (signedPrice U V D C P T (height U V C P T) R F E H true)

def physicalPrice (ε X U V D C T R F E H : ℝ) : ℝ :=
  endTerms ε X U V D T E + 2 * ∑ j ∈ indices ε X V C D,
    windowPrice U V D C T R F E H (secondHWindowScale j)

lemma height_antitone {U V C P P' T : ℝ}
    (hV : 0 < V) (hC : 0 < C) (hP : 1 ≤ P) (hT : 0 < T) (hPP : P ≤ P') :
    height U V C P' T ≤ height U V C P T := by
  have hP0 := zero_lt_one.trans_le hP
  unfold height
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hPP hT.le))
      (by positivity))

lemma endTerms_mono {ε X U V D C T A E : ℝ} (r : Ranges ε X U V D C T)
    (hAE : A ≤ E) : endTerms ε X U V D T A ≤ endTerms ε X U V D T E := by
  have hu := zero_lt_one.trans r.u
  have ht := zero_lt_one.trans_le r.t
  have hx := zero_lt_one.trans_le r.cap
  have hl := Real.log_nonneg (show 1 ≤ 2 * T by linarith [r.t])
  have hv := Real.log_nonneg (show 1 ≤ 4 * V by linarith [r.v])
  unfold endTerms
  exact add_le_add (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hAE (by positivity)))
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hAE) (by positivity))

/-- The same physical sum and the two original error terms of G39.
Only the largest possible first window needs a lower test on its height. -/
theorem physical_bound {ε X U V D C T R F E H : ℝ} (r : Ranges ε X U V D C T)
    (hY : 100 * Real.exp 6 ≤ height U V C (30 * X ^ ε * max 1 (V * C / D)) T)
    (hW : 1 ≤ U * V / T * R) (hF : 1 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F)
    (negW : Bool) (B : Table)
    (hE : energy T U V negW B ≤ E) (hH : 0 ≤ H)
    (ht : TraceControl T (U * V / T * R) H (array U V negW B)) :
    ‖physical D C T U V negW B‖ ≤ physicalPrice ε X U V D C T R F E H := by
  have hc := zero_lt_one.trans_le r.c
  have hv := zero_lt_one.trans_le r.v
  have ht₀ := zero_lt_one.trans_le r.t
  have windows (P : ℝ) (hp : 1 ≤ P) (hp' : P ≤ 30 * X ^ ε * max 1 (V * C / D))
      (negH : Bool) : ‖block D C P T U V negH negW B‖ ≤ windowPrice U V D C T R F E H P := by
    have hy := hY.trans (height_antitone hv hc hp ht₀ hp')
    apply (signed_block r.u r.v (zero_lt_one.trans_le r.d) hc hp ht₀ hy hW hF hdiv
      negH negW B hE hH ht).trans
    unfold windowPrice
    apply mul_le_mul_of_nonneg_left _ (fixedSourceCost_nonneg _ _ _)
    cases Bool.xor negH negW
    · exact le_max_left _ _
    · exact le_max_right _ _
  exact (assemble r negW B _ windows).trans (add_le_add (endTerms_mono r hE) le_rfl)

/-- Direct form for the indicated 2+1/8 power in the determinant twist.
The same proof accepts any real exponent through four. -/
theorem physical_power {ε X U V D C T R F E H p : ℝ} (r : Ranges ε X U V D C T)
    (hY : 100 * Real.exp 6 ≤ height U V C (30 * X ^ ε * max 1 (V * C / D)) T)
    (hW : 1 ≤ U * V / T * R) (hF : 1 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F)
    (negW : Bool) (B : Table)
    (hE : energy T U V negW B ≤ E) (hH : 0 ≤ H) (hp : p ≤ 4)
    (ht : max 1 (U * V / T) < U * V / T * R → ∀ t ω : ℝ,
      ‖separated T (U * V / T * R) (array U V negW B) t ω‖ ≤
        H * (1 + |t|) ^ p * (1 + |ω|) ^ 4) :
    ‖physical D C T U V negW B‖ ≤ physicalPrice ε X U V D C T R F E H :=
  physical_bound r hY hW hF hdiv negW B hE hH (traceControl_of_power hp hH _ ht)

theorem physical_fixed {ε X U V D C T F E : ℝ} (r : Ranges ε X U V D C T)
    (hY : 100 * Real.exp 6 ≤ height U V C (30 * X ^ ε * max 1 (V * C / D)) T)
    (ht : T ≤ U * V) (hF : 1 ≤ F)
    (hdiv : ∀ l : ℕ+, U * V ≤ (l : ℝ) → (l : ℝ) ≤ 4 * (U * V) →
      ((l : ℕ).divisors.card : ℝ) ≤ F)
    (negW : Bool) (B : Table) (hE : energy T U V negW B ≤ E) :
    ‖physical D C T U V negW B‖ ≤ physicalPrice ε X U V D C T 1 F E 0 := by
  have hw : 1 ≤ U * V / T * 1 := by
    rw [mul_one]
    exact (one_le_div (zero_lt_one.trans_le r.t)).mpr ht
  exact physical_bound r hY hw hF hdiv negW B hE le_rfl
    (traceControl_fixed (by rw [mul_one]; exact le_max_right _ _) _)

#print axioms ninth_moment
#print axioms weighted_integral
#print axioms spectral_payment
#print axioms traceControl_of_power
#print axioms full_switch
#print axioms array_apply
#print axioms signed_block
#print axioms physical_bound
#print axioms physical_power
#print axioms physical_fixed
end Gap287.G41.ClassicalTransfer
