import AverageInput
import Erdos287.ClassicalDI.CorrectedBound.CutoffTrim
import Erdos287.ClassicalDI.CorrectedBound.Zero

/- Carry both estimates back to the *same* physical sum before Poisson summation.
   Here X is a length cap. No hypothesis on the eventual prime threshold. -/
namespace Gap287.Signed
noncomputable section
open Erdos287 Erdos287.PairPrimeMoment Erdos287.DIMellin
open Erdos287.ClassicalDI.CorrectedBound Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

abbrev Table := ℕ → ℕ → ℤ → ℂ

def physical (D C T U V : ℝ) (negW : Bool) (B : Table) : ℂ :=
  ∑ u ∈ posWin U, ∑ v ∈ posWin V, ∑ w ∈ (win T).image (signed negW),
    ∑ c ∈ (Icc (1 : ℕ) ⌈5 * C⌉₊).subtype (0 < ·), B u v w * original D C u v c w

def energy (T U V : ℝ) (negW : Bool) (B : Table) : ℝ :=
  ∑ u ∈ posWin U, ∑ v ∈ posWin V, ∑ w ∈ (win T).image (signed negW), ‖B u v w‖ ^ 2

theorem original_eq (D C T U V : ℝ) (negW : Bool) (B : Table) :
    physical D C T U V negW B =
    sharedShortPhysicalBlock (DICutoff.schwartzPhi DICutoff.order)
      (DICutoff.schwartzPhi DICutoff.order) D C (typeISecondWindowPNats U)
      (typeISecondWindowPNats V) (sharedShortSignedWindow negW T) (typeISecondCompactPNats C)
      (fun u v w => B u v w) := by
  rw [sharedShortPhysicalBlock_eq_blockCount]
  simp only [DIPoisson.blockCount, DIPoisson.blockCells, sum_product]
  rfl

structure Ranges (ε X U V D C T : ℝ) : Prop where
  eps : 0 ≤ ε
  eps1 : ε ≤ 1
  cap : 1 ≤ X
  u : 1 < U
  v : 1 ≤ V
  d : 1 ≤ D
  c : 1 ≤ C
  t : 1 ≤ T
  ux : U ≤ X
  vx : V ≤ X
  dx : D ≤ X
  cx : C ≤ X
  tx : T ≤ X

def indices (ε X V C D : ℝ) : Finset ℕ :=
  range (secondHRoundIndex (completionHeight ε X V C D) + 1)

def height (U V C P T : ℝ) : ℝ := V * C * Real.sqrt U / (2 * Real.pi * Real.sqrt (P * T))

def endTerms (ε X U V D T E : ℝ) : ℝ :=
  Real.sqrt (160000 * D ^ 2 * U * (2 * T) * (1 + Real.log (2 * T)) ^ 3 *
    (1 + Real.log (4 * V)) ^ 3 * E) +
  100000 * (16 * ((DICutoff.order : ℝ) + 1)) ^ DICutoff.order *
    X ^ (6 - ε * (DICutoff.order : ℝ)) * Real.sqrt E

/-- In particular all frequency tests can be made on one closed real interval. -/
theorem in_range {ε X U V D C T : ℝ} (R : Ranges ε X U V D C T) {j : ℕ}
    (hj : j ∈ indices ε X V C D) :
    1 ≤ secondHWindowScale j ∧ secondHWindowScale j ≤ 30 * X ^ ε * max 1 (V * C / D) := by
  have hh := secondHRounded_scale_bounds
    (show 1 ≤ completionHeight ε X V C D from le_trans (by norm_num)
      (completionHeight_ge_two R.cap R.eps)) hj
  exact ⟨hh.1, hh.2.trans (le_of_eq (by unfold completionHeight; ring))⟩

/-- A signed window bound can be used without assuming a partial-window bound. -/
theorem assemble {ε X U V D C T : ℝ} (R : Ranges ε X U V D C T)
    (negW : Bool) (B : Table) (cost : ℝ → ℝ)
    (windows : ∀ (P : ℝ), 1 ≤ P → P ≤ 30 * X ^ ε * max 1 (V * C / D) →
      ∀ negH, ‖block D C P T U V negH negW B‖ ≤ cost P) :
    ‖physical D C T U V negW B‖ ≤
      endTerms ε X U V D T (energy T U V negW B) +
      2 * ∑ j ∈ indices ε X V C D, cost (secondHWindowScale j) := by
  have hC : 0 < C := zero_lt_one.trans_le R.c
  have hU (u : ℕ+) (hu : u ∈ typeISecondWindowPNats U) :
      U ≤ (u : ℝ) ∧ (u : ℝ) ≤ 2 * U :=
    frequencyWindow_bounds (zero_lt_one.trans R.u).le (mem_subtype.mp hu)
  have hV (v : ℕ+) (hv : v ∈ typeISecondWindowPNats V) :
      V ≤ (v : ℝ) ∧ (v : ℝ) ≤ 2 * V :=
    frequencyWindow_bounds (zero_le_one.trans R.v) (mem_subtype.mp hv)
  have tail := rounded_physical_tail_bound DICutoff.order (by norm_num [DICutoff.order])
    R.eps R.eps1 R.cap R.d R.dx R.c R.cx R.ux R.vx R.tx
    (typeISecondWindowPNats U) (typeISecondWindowPNats V) (activeCompactModuli C)
    (sharedShortSignedWindow negW T) (fun u hu => (hU u hu).2) (fun v hv => (hV v hv).2)
    (fun _ hc => (mem_filter.mp hc).2)
    (sharedShortSignedWindow_card negW (zero_le_one.trans R.t)) (fun u v w => B u v w)
  simp only [blockCount_active_moduli _ hC, blockFrequency_active_moduli _ hC] at tail
  rw [← sharedShortPhysicalBlock_eq_blockCount] at tail
  have zeroBound := Real.le_sqrt_of_sq_le (signed_zero_norm_sq_le DICutoff.order
    (zero_le_one.trans R.d) hC R.u.le R.v (show 1 ≤ 2 * T by linarith [R.t])
    (typeISecondWindowPNats U) (typeISecondWindowPNats V) (typeISecondCompactPNats C)
    (sharedShortSignedWindow negW T) (fun u hu => (hU u hu).2)
    (fun v hv => ⟨(hV v hv).1, (hV v hv).2.trans (by linarith [R.v])⟩)
    (sharedShortSignedWindow_ne_zero negW T)
    (fun w hw => (sharedShortSignedWindow_bounds negW (zero_le_one.trans R.t) w hw).2)
    (fun u v w => B u v w))
  let J := secondHRoundIndex (completionHeight ε X V C D)
  have allWindows :
      ‖∑ negH : Bool, ∑ j ∈ range (J + 1),
        sharedShortJointSignedBlock D C (secondHWindowScale j) T U V negH negW B‖ ≤
      2 * ∑ j ∈ indices ε X V C D, cost (secondHWindowScale j) := by
    apply (norm_sum_le _ _).trans
    rw [Fintype.sum_bool, two_mul]
    have oneSign (negH : Bool) :
        ‖∑ j ∈ range (J + 1), sharedShortJointSignedBlock D C
          (secondHWindowScale j) T U V negH negW B‖ ≤
        ∑ j ∈ indices ε X V C D, cost (secondHWindowScale j) := by
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro j hj
      have hj' := in_range R hj
      rw [← block_eq]
      exact windows _ hj'.1 hj'.2 negH
    exact add_le_add (oneSign _) (oneSign _)
  rw [original_eq, sharedShortPhysicalBlock_signed_rounded_decomposition D C T U V negW J]
  unfold endTerms
  rw [add_right_comm (Real.sqrt _)]
  exact norm_add₃_le.trans (add_le_add (add_le_add zeroBound allWindows) tail)

#print axioms original_eq
#print axioms in_range
#print axioms assemble
end
end Gap287.Signed
