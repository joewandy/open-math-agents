import G41DoubleSmooth
import G41DoublePrice

/-! Replace a sharp frequency cut by an arbitrary bounded taper. The
extra term is supported entirely in the high-frequency tail. -/
noncomputable section
namespace Gap287.G41.Double
open Finset MeasureTheory Erdos287 Erdos287.PairPrimeMoment Erdos287.RatioAverage
open scoped Classical SchwartzMap FourierTransform
attribute [local instance] lcmNeZero
set_option maxHeartbeats 1800000

universe u v
variable {I : Type u} {J : Type v} {w : Window} {f : Family I J}
  {D F H U N Rc : ℕ} {P S R B ε κ : ℝ} {β γ : ℕ → ℂ}

variable {W : ℝ} {α : ℤ} {ω : ℤ → ℂ}

/-- A weighted finite part of the high tail, with arbitrary phases. -/
theorem finiteHigh (w : Window) (x y : Atom) (m n : ℕ) (p : 0 < W)
    {j : ℕ} (hj : 2 ≤ j) (G : ℤ → ℂ) (T : Finset ℤ)
    (hg : ∀ h ∈ T, W < |(h:ℝ)| ∧ ‖G h‖ ≤ ‖freq w x y m n h‖) :
    ‖∑ h ∈ T, G h‖ ≤ tailCost w W j (period x y) := by
  have L : (0:ℝ) < period x y := by exact_mod_cast periodPos x y
  let A := ∫ u : ℝ, ‖iteratedDeriv j (w.ψ : ℝ → ℂ) u‖
  let K := (period x y:ℝ)⁻¹ * A * ((period x y:ℝ)/W)^j * W^2
  have az : 0 ≤ A := integral_nonneg (fun _ => norm_nonneg _)
  have kz : 0 ≤ K := by unfold K; positivity
  have pt (h : ℤ) (hh : h ∈ T) : ‖G h‖ ≤ K * ((h:ℝ)^2)⁻¹ := by
    apply (hg h hh).2.trans
    rw [freqEq,norm_mul,norm_mul,norm_inv,Complex.norm_natCast]
    apply (mul_le_mul (mul_le_mul_of_nonneg_left
      (schwartz_fourier_tail_bound w.ψ j hj L p (hg h hh).1) (by positivity))
        (pairedCRTPhase_norm_le _ _ _ _ _ _ _) (norm_nonneg _) (by positivity)).trans_eq
    unfold K A
    ring
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum pt).trans
  rw [← mul_sum]
  have s := finite_square_reciprocal_nonzero T (by
    intro h hh he
    have large := (hg h hh).1
    rw [he,Int.cast_zero,abs_zero] at large
    exact p.not_ge large.le)
  apply (mul_le_mul_of_nonneg_left s kz).trans_eq
  unfold K A tailCost
  ring

theorem absentHigh (wp : 0 < W) {h : ℤ} (hh : h ∉ DIPoisson.finiteFrequencies ⌊W⌋₊) :
    W < |(h:ℝ)| := by
  have d : ⌊W⌋₊ < h.natAbs :=
    lt_of_not_ge (fun a => hh ((DIPoisson.mem_finiteFrequencies _ _).mpr a))
  simpa only [Nat.cast_natAbs,Int.cast_abs] using (Nat.floor_lt wp.le).mp d

theorem Taper.complete (t : Taper W ω) (wp : 0 < W) (G : ℤ → ℂ)
    (A : Finset ℤ) (ha : DIPoisson.finiteFrequencies ⌊3*W⌋₊ ⊆ A) :
    (∑ h ∈ A, if h=0 then 0 else ω h * G h) =
      ∑ h ∈ DIPoisson.finiteFrequencies ⌊3*W⌋₊, if h=0 then 0 else ω h * G h := by
  symm
  apply sum_subset ha
  intro h _ hno
  simp [t.zero _ (absentHigh (by positivity : 0 < 3*W) hno)]

def taperedSignal (w : Window) (D : ℕ) (W : ℝ) (α : ℤ) (ω : ℤ → ℂ)
    (x y : Atom) (g l r : ℕ) : ℂ :=
  if a : Active D x y g l r then
    ∑ h ∈ DIPoisson.finiteFrequencies ⌊3*W⌋₊, if h=0 then 0 else ω h * peeledTerm a w α h
  else 0

def taperedMoving (w : Window) (D N : ℕ) (W : ℝ) (α : ℤ) (ω : ℤ → ℂ) (β : ℕ → ℂ)
    (x y : Atom) :=
  ∑ g ∈ Icc 1 D, ∑ l ∈ Icc 1 (N/g), ∑ r ∈ Icc 1 (N/g),
    β (g*l) * star (β (g*r)) * taperedSignal w D W α ω x y g l r

def taperedSum (w : Window) (f : Family I J) (D N : ℕ) (W : ℝ)
    (α : ℤ) (ω : ℤ → ℂ) (β : ℕ → ℂ) :=
  f.collect (taperedMoving w D N W α ω β)

theorem taperTail (w : Window) {x y : Atom} {g l r : ℕ} (a : Active D x y g l r)
    (p : 0 < W) {j : ℕ} (hj : 2 ≤ j) (t : Taper W ω) (α : ℤ) :
    ‖peeledSignal w D W α x y g l r - taperedSignal w D W α ω x y g l r‖ ≤
      tailCost w W j (period x y) := by
  let A := DIPoisson.finiteFrequencies ⌊W⌋₊
  let T := DIPoisson.finiteFrequencies ⌊3*W⌋₊
  let G : ℤ → ℂ := fun h => if h=0 then 0 else ω h * peeledTerm a w α h
  have sub : A ⊆ T := by
    intro h hh
    exact (DIPoisson.mem_finiteFrequencies _ _).mpr
      (((DIPoisson.mem_finiteFrequencies _ _).mp hh).trans
        (Nat.floor_mono (by linarith : W ≤ 3*W)))
  have eq : peeledSignal w D W α x y g l r = ∑ h ∈ A, G h := by
    rw [peeledSignal,dite_eq_left a]
    apply sum_congr rfl
    intro h hh
    by_cases hz : h=0
    · simp [G,hz]
    have q := (Nat.cast_le (α:=ℝ)).mpr ((DIPoisson.mem_finiteFrequencies _ _).mp hh)
    have u : |(h:ℝ)| ≤ W := by
      simpa only [Nat.cast_natAbs,Int.cast_abs] using q.trans (Nat.floor_le p.le)
    simp [G,t.one h hz u]
  rw [eq,taperedSignal,dite_eq_left a,norm_sub_rev]
  change ‖(∑ h ∈ T, G h) - ∑ h ∈ A, G h‖ ≤ _
  rw [← sum_sdiff sub,add_sub_cancel_right]
  apply finiteHigh w x y (g*l) (g*r) p hj
  intro h hh
  have high := absentHigh p (mem_sdiff.mp hh).2
  have hz : h ≠ 0 := by
    intro e
    rw [e,Int.cast_zero,abs_zero] at high
    exact p.not_ge high.le
  refine ⟨high,?_⟩
  simp only [G,ite_eq_right hz,peeledTerm,a.frequency,norm_mul,waveNorm,mul_one]
  exact mul_le_of_le_one_left (norm_nonneg _) (t.bounded h)

#print axioms finiteHigh
#print axioms Taper.complete
#print axioms taperTail
end Gap287.G41.Double
