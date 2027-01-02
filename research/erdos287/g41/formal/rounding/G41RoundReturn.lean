import G41Untested
import G41Progression

/-! Rounding for exactly the three untested entries in Main.Single.
All scalar factors and all powers of the ordinary harmonic sum are retained. -/
noncomputable section
namespace Gap287.G41.Rounding
open Finset Real Gap287.G41.Polynomial
set_option maxHeartbeats 2000000

def error (k : ℕ) : ℝ := 1/(10^12*(k:ℝ)^2)

def unit (a : Main.Data) (l r : Option ℕ) :=
  model a.b.k a.v a.R l r / a.I^a.b.k

def z (a : Main.Data) := a.J / (a.w*a.v)

def base (a : Main.Data) (l : Option ℕ) (x : ℕ) :=
  poly a.b.k a.v a.R a.b.T l ∅ x

def Unscaled (a : Main.Data) : Prop := ∀ l r : Option ℕ,
  |(∑ x ∈ a.test.nodes, a.test.w * base a l x * base a r x) - unit a l r| ≤ error a.b.k

structure Transfer (a : Main.Data) : Prop where
  mass : |(∑ x ∈ a.test.nodes, Moment.short a.test x) - unit a none none| ≤ error a.b.k
  cross : ∀ i, |(∑ x ∈ a.test.nodes, a.test.w*a.test.P x*a.test.Z i x) -
    z a * unit a none (some i)| ≤ error a.b.k
  extra : ∀ i j, |(∑ x ∈ a.test.nodes, a.test.w*a.test.Z i x*a.test.Z j x) -
    (z a)^2 * unit a (some i) (some j)| ≤ error a.b.k

variable {a : Main.Data} {M v : ℕ} {b : Forms}

theorem zBounds (h : Main.H a) : 0 ≤ z a ∧ z a ≤ 1 := by
  obtain ⟨lo,hi,large⟩ := Rate.logs a.b.size
  have kp : 0 < (a.b.k:ℝ) := by linarith only [large]
  have el : 0 < log (a.b.k:ℝ)-19 := by linarith only [lo]
  have vp := h.vp
  have hp : 0 < Rate.height a.b.k a.v := by unfold Rate.height;positivity
  have dp := mul_pos h.wp' hp
  obtain ⟨_,_,low,up,_⟩ := Rate.ratios h large lo hi
  have lj := (le_div_iff₀ dp).mp low
  have uj := (div_le_iff₀ dp).mp up
  have small := h.small
  unfold Rate.cut at small
  have short : 3000*Rate.height a.b.k a.v ≤ a.v := by linarith only [small,vp]
  have m := mul_le_mul_of_nonneg_left short h.wp'.le
  have j : a.J ≤ a.w*a.v := by
    linarith only [m,uj,mul_le_mul_of_nonneg_right h.subset vp.le,
      mul_le_mul_of_nonneg_right hi.le dp.le,dp]
  have pos := mul_pos (show 0 < log (a.b.k:ℝ)-20.001 by linarith only [lo]) dp
  exact ⟨div_nonneg (pos.le.trans lj) (mul_pos h.wp vp).le,(div_le_one (mul_pos h.wp vp)).mpr j⟩

theorem applyScalars (u : Unscaled a) (bounds : 0 ≤ z a ∧ z a ≤ 1) : Transfer a := by
  obtain ⟨zp,zu⟩ := bounds
  refine ⟨?_,?_,?_⟩
  · have e (x : ℕ) : Moment.short a.test x = a.test.w * base a none x * base a none x := by
      rw [Moment.short,sq,← mul_assoc]
      rfl
    simp only [e]
    exact u none none
  · intro i
    have e (x : ℕ) : a.test.w*a.test.P x*a.test.Z i x =
        z a * (a.test.w * base a none x * base a (some i) x) := by
      change a.test.w * base a none x * (z a * base a (some i) x) = _
      ring
    simp only [e,← mul_sum,← mul_sub,abs_mul,abs_of_nonneg zp]
    exact (mul_le_of_le_one_left (abs_nonneg _) zu).trans (u none (some i))
  intro i j
  have e (x : ℕ) : a.test.w*a.test.Z i x*a.test.Z j x =
      (z a)^2 * (a.test.w * base a (some i) x * base a (some j) x) := by
    change a.test.w * (z a * base a (some i) x) * (z a * base a (some j) x) = _
    ring
  simp only [e,← mul_sum,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg (z a))]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ zp zu)).trans (u (some i) (some j))

variable (s : Setup.Genuine b v) (big : Family.threshold (Family.exponent 4083 4079) ≤ M)
include big

theorem firstTransfer : Unscaled (Progression.data M s) := by
  let R := (Progression.data M s).R
  have e : R = b.W.lcm v := (Progression.actual s M).1
  intro l r
  change |(∑ x ∈ b.sample M, 1/(Length.mass b M * (I b.k (Length.V b M) R)^b.k) *
        poly b.k (Length.V b M) R b.T l ∅ x * poly b.k (Length.V b M) R b.T r ∅ x) -
      model b.k (Length.V b M) R l r / (I b.k (Length.V b M) R)^b.k| ≤ error b.k
  rw [e]
  exact (normalized big s l r).trans (tiny b big)

theorem transfer : Transfer (Progression.data M s) :=
  applyScalars (firstTransfer s big) (zBounds (Progression.harmonics s big))

theorem margin :
    error b.k ≤ 0.0000001 ∧ error b.k ≤ 0.0000001*(Progression.data M s).d ∧
      error b.k ≤ 0.0000001*(Progression.data M s).d^2 := by
  let d := (Progression.data M s).d
  have kp : (2:ℝ) ≤ b.k := by exact_mod_cast b.kLower
  have lo : 35 < (b.k:ℝ)*d := (Progression.rate s big).1
  have pos : (0:ℝ) < 10^12*(b.k:ℝ)^2 := by positivity
  rw [error,div_le_iff₀ pos,div_le_iff₀ pos,div_le_iff₀ pos]
  have step := mul_le_mul_of_nonneg_left lo.le (Nat.cast_nonneg (α := ℝ) b.k)
  have quad := pow_le_pow_left₀ (by norm_num) lo.le 2
  change _ ∧ 1 ≤ 0.0000001*d*_ ∧ 1 ≤ 0.0000001*d^2*_
  exact ⟨by nlinarith only [kp],by linarith only [step,kp],by linarith only [quad]⟩

#print axioms zBounds
#print axioms applyScalars
#print axioms firstTransfer
#print axioms transfer
#print axioms margin
end Gap287.G41.Rounding
