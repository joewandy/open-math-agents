import G41RosserProfile
import G41Partner

/-! Return the normalized upper, lower and difference estimates to the
short and long prime blocks in the partner test. -/
noncomputable section
namespace Gap287.G41.Rosser
open Finset Real Price
set_option maxHeartbeats 2000000

variable {C : Curves} {c D s z V d : ℝ} {P : Finset ℕ} {g : ℕ → ℝ} {Z v : ℕ}

theorem Normalized.upperBound (e : Normalized C c) (h0 : Density P g z)
    (zp : 0 < z) (level : D = s*z) (dom : 1 ≤ s) :
    weight (through P z) true D g / miss P g z ≤ c*C.U s + E := by
  have t := L2 (up := true) e.profile h0 zp level dom
  change (weight (through P z) true D g - miss P g z) / miss P g z ≤
      c*C.U s + -1 + E at t
  rw [sub_div,div_self (h0.pos _).ne'] at t
  linarith only [t]

theorem Normalized.lowerBound (e : Normalized C c) (h0 : Density P g z)
    (zp : 0 < z) (level : D = s*z) (dom : 2 ≤ s) :
    c*C.L s - E ≤ weight (through P z) false D g / miss P g z := by
  have t := L2 (up := false) e.profile h0 zp level dom
  change (miss P g z - weight (through P z) false D g) / miss P g z ≤
      c*(-C.L s) + 1 + E at t
  rw [sub_div,div_self (h0.pos _).ne'] at t
  linarith only [t]

def ratio (P : Finset ℕ) (up : Bool) (D : ℝ) (g : ℕ → ℝ) :=
  weight P up D g / survival P g

theorem blockExact (Z v : ℕ) (a b : ℝ) :
    through (block Z v a b) b = block Z v a b := by
  exact filter_true_of_mem fun _ hp => (blockSpec.mp hp).2.2.2.2

theorem blockPos {a b : ℝ} (h0 : Density (block Z v a b) g b) :
    0 < survival (block Z v a b) g := by
  have t := h0.pos b
  rwa [miss,blockExact] at t

theorem blockSandwich {a b : ℝ} (h0 : Density (block Z v a b) g b) (D : ℝ) :
    ratio (block Z v a b) false D g ≤ 1 ∧ 1 ≤ ratio (block Z v a b) true D g := by
  rw [ratio,ratio,div_le_iff₀ (blockPos h0),le_div_iff₀ (blockPos h0),one_mul]
  exact sandwich h0.pr h0.units D

def delta : ℝ := 0.0000011

theorem shortParameter (V : ℝ) : shortLevel V = 4000000*small V := by
  unfold small shortLevel
  ring

theorem Normalized.shortDifference (e : Normalized C c) (vp : 0 < V)
    (h0 : Density (short Z v V) g (small V)) :
    ratio (short Z v V) true (shortLevel V) g -
      ratio (short Z v V) false (shortLevel V) g ≤ delta := by
  have vp' : 0 < small V := mul_pos (by norm_num) vp
  have u := e.upperBound h0 vp' (shortParameter V) (by norm_num)
  have l := e.lowerBound h0 vp' (shortParameter V) (by norm_num)
  unfold ratio short
  rw [miss,short,blockExact] at l u
  have t := mul_le_mul_of_nonneg_left (e.leTwo (by norm_num : (1:ℝ) ≤ 4000000)) e.cp.le
  unfold G spread at t
  unfold E at l u
  unfold delta
  linarith only [t,e.scale,u,l]

theorem longParameter (V d : ℝ) (zp : 0 < z) :
    d*V = (d/z)*(z*V) := by rw [← mul_assoc,div_mul_cancel₀ _ zp.ne']

theorem Normalized.longUpper (e : Normalized C c) (vp : 0 < V)
    (h0 : Density (long Z v V z) g (z*V)) (zp : 0 < z) (dom : z ≤ d) :
    ratio (long Z v V z) true (d*V) g ≤ c*C.U (d/z) + E := by
  have t := e.upperBound h0 (mul_pos zp vp) (longParameter V d zp)
    ((one_le_div zp).mpr dom)
  unfold ratio long
  rwa [miss,long,blockExact] at t

theorem Normalized.longLower (e : Normalized C c) (vp : 0 < V)
    (h0 : Density (long Z v V z) g (z*V)) (zp : 0 < z) (dom : 2*z ≤ d) :
    c*C.L (d/z) - E ≤ ratio (long Z v V z) false (d*V) g := by
  have t := e.lowerBound h0 (mul_pos zp vp) (longParameter V d zp)
    ((le_div_iff₀ zp).mpr dom)
  unfold ratio long
  rwa [miss,long,blockExact] at t

#print axioms Normalized.upperBound
#print axioms Normalized.lowerBound
#print axioms blockExact
#print axioms blockPos
#print axioms blockSandwich
#print axioms shortParameter
#print axioms Normalized.shortDifference
#print axioms longParameter
#print axioms Normalized.longUpper
#print axioms Normalized.longLower
end Gap287.G41.Rosser
