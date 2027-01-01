import G41DoubleRates
import G41DoubleMargin

/-! Direct application of the first-square estimate with the G41 scales,
including the integer intersection and primitive conductor cutoffs. -/
noncomputable section
namespace Gap287.G41.Double
open Finset MeasureTheory Erdos287 Erdos287.PairPrimeMoment Erdos287.RatioAverage
open scoped Classical SchwartzMap FourierTransform
attribute [local instance] lcmNeZero
set_option maxHeartbeats 1800000

open Real

namespace Rates
universe u v
variable {I : Type u} {J : Type v} {w : Window} {f : Family I J}
  {D F H U N Rc : ℕ} {P S R B ε κ : ℝ} {β γ : ℕ → ℂ}

variable {v₀ M W : ℝ}

abbrev prepared (v S : ℝ) (F U N : ℕ) (γ : ℕ → ℂ) :=
  Short F (conductor v) (ceiling v S) U N (weights v) (cutoff v)
    (weights v / cutoff v) (weights v^4*saving v) (truncate (cutoff v) γ) γ

abbrev layout (w : Window) (f : Family I J) (v S R : ℝ) (F U : ℕ) :=
  Layout w f (discard v) F (ceiling v S) U (weights v) S R

theorem ofPrefix {x K : ℝ} (xp : 0 < x) (lx : Real.log x = v₀) (v : Height v₀)
    (sp : 1 ≤ S) (sn : S*tolerance v₀ ≤ N) (np : 1 ≤ N) (nl : log N ≤ 2*v₀)
    (kp : 0 ≤ K) (kn : K ≤ N) (a : ℕ → ℕ → ℂ)
    (mask : ∀ A n, (if n.Coprime A then a 1 n else 0) = a A n)
    (moments : ∀ p : ℕ, 1 ≤ p → p ≤ 4 → moment N p (a 1) ≤
      (2+log x)^(8*p) * ((N:ℝ) * (1+log (256*x))^(2^(8*p):ℕ)))
    (prefixBound : ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ exp (v₀^(0.1:ℝ)) → q.Coprime F →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ∀ A d : ℕ, 1 ≤ A → 1 ≤ d →
        ‖∑ n ∈ Icc 1 N, (if n.Coprime d then a A n else 0)*χ n‖ ≤
          (K*(A.divisors.card:ℝ)^2*saving v₀) * (d.divisors.card:ℝ)^2) :
    prepared v₀ S F U N (a 1) := by
  have hs : 1 ≤ ceiling v₀ S := (conductorPos v).trans (le_max_left _ _)
  have hn : ceiling v₀ S ≤ N := (Nat.cast_le (α:=ℝ)).mp
    ((le_mul_of_one_le_right (Nat.cast_nonneg _) (cutoffOne v)).trans
      (ceilingBound v sp sn))
  have lg : 1+log (ceiling v₀ S) ≤ weights v₀ :=
    logAllowance v ((log_le_log (by exact_mod_cast hs : (0:ℝ) < ceiling v₀ S)
      (Nat.cast_le.mpr hn)).trans nl)
  have m (p : ℕ) (lo : 1 ≤ p) (hi : p ≤ 4) : moment N p (a 1) ≤ weights v₀^2*N := by
    apply (moments p lo hi).trans
    rw [lx]
    exact momentAllowance v xp lx _ (by positivity) p hi
  refine Short.fromPrefix (weightOne v) (zero_lt_one.trans_le (cutoffOne v))
    kp kn (show 0 ≤ saving v₀ from (exp_pos _).le) np (conductorPos v) (le_max_left _ _)
    hn lg a mask (m 2 (by decide) (by decide)) (m 4 (by decide) (by decide)) ?_
  exact fun q _ r => prefixBound q (conductorLe r)

theorem margin (v : Height v₀) (sp : 1 ≤ S) (rp : 1 ≤ R)
    (sn : S*tolerance v₀ ≤ N) (qm : S*R*tolerance v₀ ≤ M) :
    Margin (discard v₀) N (conductor v₀) (ceiling v₀ S) M (weights v₀) S R (cutoff v₀)
      (weights v₀^4*saving v₀) := by
  have s := zero_le_one.trans sp
  exact ⟨cutoffOne v,primitive v,low v,ceilingBound v sp sn,divisor v,
    (mul_le_mul_of_nonneg_left (moderate v) s).trans sn,
    (mul_le_mul_of_nonneg_left (moderate v) (mul_nonneg s (zero_le_one.trans rp))).trans qm⟩

theorem result (v : Height v₀) (g : layout w f v₀ S R F U)
    (s : prepared v₀ S F U N γ)
    (sn : S*tolerance v₀ ≤ N) (qm : S*R*tolerance v₀ ≤ w.M) (nl : log N ≤ 2*v₀)
    (c : Cutoff w f W) (A : Targets g)
    (h : Hits w f N (weights v₀) (truncate (cutoff v₀) γ))
    (α : I → ℕ → ℂ) (on : ∀ i ∈ f.outside, ∀ u ∈ Icc 0 w.Y, α i u ≠ 0 → w.ψ u = 1)
    (e : ∀ i ∈ f.outside, (∑ u ∈ Icc 0 w.Y, ‖α i u‖ ^ 2) ≤ w.M*weights v₀)
    (nonzero : ‖spectral w f (discard v₀) N W (truncate (cutoff v₀) γ)‖ ≤
      reference N w.M S * (1/cutoff v₀)) :
    ‖f.weighted w N (truncate (cutoff v₀) γ) α‖ ≤
      w.M*N*(Real.sqrt (Real.sqrt (cutoff v₀)))⁻¹ := by
  apply g.quarter s (margin v g.sp g.rp sn qm) (logAllowance v nl) c A h α on _ nonzero (fit v)
  simpa only [pow_two] using g.energy (zero_le_one.trans (weightOne v)) e

#print axioms ofPrefix
#print axioms margin
#print axioms result
end Rates
end Gap287.G41.Double
