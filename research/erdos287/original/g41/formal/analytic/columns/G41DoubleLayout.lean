import G41DoubleCauchy
import G41DoubleRestore
import G41DoubleLedger

/-! Explicit finite hypotheses for the two columns. The inner modulus is
the full unshared product, including each column's moving auxiliary factor.
No disjointness between the two copies is assumed. -/
noncomputable section
namespace Gap287.G41.Double
open Finset MeasureTheory Erdos287 Erdos287.PairPrimeMoment Erdos287.RatioAverage
open scoped Classical SchwartzMap FourierTransform
attribute [local instance] lcmNeZero
set_option maxHeartbeats 1800000

universe u v
variable {I : Type u} {J : Type v} {w : Window} {f : Family I J}
  {D F H U N Rc : ℕ} {P S R B ε κ : ℝ} {β γ : ℕ → ℂ}

structure Layout (w : Window) (f : Family I J) (D F H U : ℕ) (P S R : ℝ) where
  shared : I → ℕ
  base : I → ℕ
  pp : 1 ≤ P
  sp : 1 ≤ S
  rp : 1 ≤ R
  dp : 0 < D
  up : 0 < U
  cp : w.C ≤ P
  upper : (U:ℝ) ≤ P*R
  lg : 1+Real.log U ≤ P
  outer : (f.outside.card:ℝ) ≤ S*P
  labels : ∀ s, (∑ i ∈ f.outside, mark (shared i = s)) ≤ P
  low : ∀ i ∈ f.outside, S ≤ shared i
  maxLong : ∀ i ∈ f.outside, (shared i:ℝ)*U ≤ w.M
  maxMean : ∀ i ∈ f.outside, shared i * D ≤ H
  baseUnit : ∀ i ∈ f.outside, (base i).Coprime (shared i)
  multiplicity : ∀ i ∈ f.outside, ∀ r,
    (∑ j ∈ f.inside i, mark ((f.atom i j).r = r)) ≤ P
  valid : ∀ i ∈ f.outside, ∀ j ∈ f.inside i,
    (f.atom i j).s = shared i ∧ (f.atom i j).c ≡ base i [MOD shared i]
  lower : ∀ i ∈ f.outside, ∀ j ∈ f.inside i, R ≤ (f.atom i j).r
  bound : ∀ i ∈ f.outside, ∀ j ∈ f.inside i, (f.atom i j).r ≤ U
  unit : ∀ i ∈ f.outside, ∀ j ∈ f.inside i, (f.atom i j).q.Coprime F
  cap : ∀ i ∈ f.outside, ∀ j ∈ f.inside i, ((f.atom i j).q.divisors.card:ℝ) ≤ P
  weights : ∀ i ∈ f.outside, ∀ j ∈ f.inside i, ‖f.weight i j‖ ≤ P
  periods : ∀ t ∈ f.indices, ((period (f.fst t) (f.snd t)).divisors.card:ℝ) ≤ P

/-- Accessible intersection targets after scaling. The two columns may use
different targets, including at a common auxiliary prime. -/
def Targets (g : Layout w f D F H U P S R) :=
  ∀ i ∈ f.outside, ∀ d ∈ Icc 1 U, ∃ T : Finset ℕ, (T.card:ℝ) ≤ P ∧
    (∀ t ∈ T, t.Coprime (g.shared i * d)) ∧
    ∀ j ∈ f.inside i, d ∣ (f.atom i j).r →
      ∃ t ∈ T, (f.atom i j).c ≡ t [MOD g.shared i * d]

/-- The only divisor-count bound needed on actual, as opposed to mean, terms. -/
def Hits (w : Window) (f : Family I J) (N : ℕ) (P : ℝ) (β : ℕ → ℂ) :=
  ∀ i ∈ f.outside, ∀ u ∈ Icc 0 w.Y, w.ψ u ≠ 0 →
    ∀ n ∈ Icc 1 N, β n ≠ 0 →
      (∑ j ∈ f.inside i, mark (Hit (f.atom i j) u n)) ≤ P

namespace Layout
variable (g : Layout w f D F H U P S R)
include g

theorem p0 : 0 ≤ P := zero_le_one.trans g.pp
theorem spos : 0 < S := zero_lt_one.trans_le g.sp
theorem rpos : 0 < R := zero_lt_one.trans_le g.rp

theorem range {i : I} (hi : i ∈ f.outside) {j : J} (hj : j ∈ f.inside i) :
    (f.atom i j).r ∈ Icc 1 U :=
  mem_Icc.mpr ⟨(f.atom i j).rp,g.bound _ hi _ hj⟩

theorem guarded {i : I} (hi : i ∈ f.outside) {j : J} (hj : j ∈ f.inside i) :
    (f.atom i j).r ∈ guard U P :=
  mem_filter.mpr ⟨g.range hi hj,tau_of_dvd (f.atom i j).qp
    (show (f.atom i j).r ∣ (f.atom i j).q from dvd_mul_left _ _) (g.cap _ hi _ hj)⟩

theorem inside {i : I} (hi : i ∈ f.outside) :
    ((f.inside i).card:ℝ) ≤ P*U := by
  simpa using sumMapped (T:=f.inside i) (Icc 1 U) (fun j => (f.atom i j).r) (fun _ => (1:ℝ))
    (fun _ hj => g.range hi hj) (fun _ _ => zero_le_one) (fun _ _ => g.multiplicity _ hi _)

theorem same {t : Index I J} (ht : t ∈ f.indices) : (f.fst t).s = (f.snd t).s :=
  (g.valid _ (f.mem.mp ht).1 _ (f.mem.mp ht).2.1).1.trans
    (g.valid _ (f.mem.mp ht).1 _ (f.mem.mp ht).2.2).1.symm

theorem sameClass {t : Index I J} (ht : t ∈ f.indices) :
    (f.fst t).c ≡ (f.snd t).c [MOD (f.fst t).s] := by
  obtain ⟨hi,hj,hk⟩ := f.mem.mp ht
  unfold Family.fst Family.snd
  rw [(g.valid _ hi _ hj).1]
  exact (g.valid _ hi _ hj).2.trans (g.valid _ hi _ hk).2.symm

theorem sharedEq {t : Index I J} (ht : t ∈ f.indices) :
    common (f.fst t) (f.snd t) = g.shared t.1 * delta (f.fst t) (f.snd t) := by
  rw [commonEq (g.same ht),show (f.fst t).s = g.shared t.1 from
    (g.valid _ (f.mem.mp ht).1 _ (f.mem.mp ht).2.1).1]

theorem small {t : Index I J} (ht : t ∈ f.indices) (d : delta (f.fst t) (f.snd t) ≤ D) :
    common (f.fst t) (f.snd t) ∈ eligible F H P := by
  have hi := (f.mem.mp ht).1
  have hj := (f.mem.mp ht).2.1
  have div : common (f.fst t) (f.snd t) ∣ (f.fst t).q := Nat.gcd_dvd_left _ _
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨commonPos _ _,?_⟩,
    (g.unit _ hi _ hj).of_dvd_left div,tau_of_dvd (f.fst t).qp div (g.cap _ hi _ hj)⟩
  rw [g.sharedEq ht]
  exact (Nat.mul_le_mul_left _ d).trans (g.maxMean _ hi)

theorem lowerCommon {t : Index I J} (ht : t ∈ f.indices) :
    S * delta (f.fst t) (f.snd t) ≤ (common (f.fst t) (f.snd t):ℝ) := by
  rw [g.sharedEq ht,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (g.low _ (f.mem.mp ht).1) (by positivity)

theorem lowerQ {i : I} (hi : i ∈ f.outside) {j : J} (hj : j ∈ f.inside i) :
    S*R ≤ ((f.atom i j).q:ℝ) := by
  rw [Atom.q,(g.valid _ hi _ hj).1,Nat.cast_mul]
  exact mul_le_mul (g.low _ hi) (g.lower _ hi _ hj) g.rpos.le (Nat.cast_nonneg _)

theorem lowerPeriod {t : Index I J} (ht : t ∈ f.indices) :
    S * R^2 ≤ (period (f.fst t) (f.snd t):ℝ) * delta (f.fst t) (f.snd t) := by
  obtain ⟨hi,hj,hk⟩ := f.mem.mp ht
  rw [← Nat.cast_mul,periodEq (g.same ht),Nat.cast_mul,pow_two,← mul_assoc]
  exact mul_le_mul (g.lowerQ hi hj) (g.lower _ hi _ hk) g.rpos.le (Nat.cast_nonneg _)

def scale (M P S R : ℝ) := M*P/(S*R^2)

theorem scale0 : 0 ≤ scale w.M P S R := by
  have := g.p0
  have := w.mp
  have := g.spos
  unfold scale
  positivity

theorem volume {t : Index I J} (ht : t ∈ f.indices) :
    w.M*w.C / period (f.fst t) (f.snd t) ≤
      scale w.M P S R * delta (f.fst t) (f.snd t) := by
  have mp := w.mp
  have sp := g.spos
  have rp := g.rpos
  have pp := g.p0
  have lp : 0 < (period (f.fst t) (f.snd t):ℝ) := by exact_mod_cast periodPos _ _
  unfold scale
  rw [div_mul_eq_mul_div,div_le_div_iff₀ lp (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left g.cp mp.le)
      (by positivity : 0 ≤ S*R^2))
  exact (mul_le_mul_of_nonneg_left (g.lowerPeriod ht) (by positivity : 0 ≤ w.M*P)).trans_eq
    (by ring)

theorem factor {t : Index I J} (ht : t ∈ f.indices) : ‖f.factor t‖ ≤ P^2 := by
  obtain ⟨hi,hj,hk⟩ := f.mem.mp ht
  rw [Family.factor,norm_mul,norm_star,pow_two]
  exact mul_le_mul (g.weights _ hi _ hj) (g.weights _ hi _ hk) (norm_nonneg _) g.p0

theorem card : (f.indices.card:ℝ) ≤ S*P * (P*U)^2 := by
  rw [show (f.indices.card:ℝ) = ∑ _ ∈ f.indices, (1:ℝ) by simp,f.sumReal]
  apply sumCap g.outer (sq_nonneg _)
  intro i hi
  simpa [pow_two] using mul_self_le_mul_self (Nat.cast_nonneg _) (g.inside hi)

theorem sumDelta :
    (∑ t ∈ f.indices, (delta (f.fst t) (f.snd t):ℝ)) ≤ S*P * ((P*U)^2 * P) := by
  have p0 := g.p0
  rw [f.sumReal]
  apply sumCap g.outer (by positivity)
  intro i hi
  exact (gcdSum (T:=f.inside i) (fun j => (f.atom i j).r) (fun _ hj => g.range hi hj) p0
    (fun _ _ => g.multiplicity i hi _)).trans (mul_le_mul_of_nonneg_left g.lg (sq_nonneg _))

theorem sumBig :
    (∑ t ∈ f.indices, mark (D < delta (f.fst t) (f.snd t))) ≤ S*P * ((P*U)^2 / D) := by
  rw [f.sumReal]
  apply sumCap g.outer (by positivity)
  intro i hi
  exact gcdTail (T:=f.inside i) (fun j => (f.atom i j).r) g.dp
    (fun _ hj => g.range hi hj) g.p0 (fun _ _ => g.multiplicity i hi _)

#print axioms lowerPeriod
#print axioms sumDelta
#print axioms sumBig
end Layout
end Gap287.G41.Double
