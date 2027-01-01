import G41MertensShift
import G41RosserMass

/-! Every subset of the primes beyond Z satisfies the required interval
estimate, for either partner law. The left endpoint may itself be log p. -/
noncomputable section
namespace Gap287.G41.Mertens
open Finset Real Wheel Rosser Setup
set_option maxHeartbeats 2400000

variable {k : ℕ} {P : Finset ℕ} {g : ℕ → ℝ} {x y : ℝ}

private lemma endRatio {d s : ℝ} (xp : 0 < x) (yp : 0 < y)
    (a : (1-η)*x ≤ (1+η)^2*y*d) (b : (1-η)*d ≤ s) :
    1 ≤ K*(y/x)*s := by
  have c := mul_le_mul_of_nonneg_left b yp.le
  rw [← mul_div_assoc,div_mul_eq_mul_div,one_le_div xp]
  unfold K
  unfold η at a c
  linarith only [a,c,xp]

theorem interval (rs : Input) (sz : k = 11*2^4079) (h : Partner k g)
    (pr : valid P) (cut : ∀ p ∈ P, Z k < p) (xp : 0 < x) (xy : x ≤ y)
    (span : ∀ p ∈ P, x ≤ lg p ∧ lg p < y) :
    1 ≤ K*(y/x)*survival P g := by
  have yp := xp.trans_le xy
  rcases P.eq_empty_or_nonempty with rfl|non
  · rw [survival,prod_empty,mul_one,← mul_div_assoc,one_le_div xp,K]
    linarith only [xp,xy]
  let u := max (lg (Z k)) (x/(1+η))
  have low : 10^22 ≤ u := (cutoffHuge sz).2.2.trans (le_max_left _ _)
  have near : x ≤ u * (1+η) := (div_le_iff₀ rightPos).mp (le_max_right _ _)
  have before (p) (hp : p ∈ P) : u < lg p := by
    apply max_lt
    · exact log_lt_log (Nat.cast_pos.mpr (Progression.below sz).1)
        (by exact_mod_cast cut p hp)
    · apply lt_of_lt_of_le _ (span p hp).1
      rw [div_lt_iff₀ rightPos]
      linarith only [mul_pos xp etaPos]
  obtain ⟨p,hp⟩ := non
  have uy := (before p hp).trans (span p hp).2
  have disj : Disjoint (closed u) P := disjoint_left.mpr fun _ a b =>
    (before _ b).not_ge (closedSpec.mp a).2
  have sub : closed u ∪ P ⊆ closed y := by
    intro q hq
    apply closedSpec.mpr
    rcases mem_union.mp hq with l|r
    · exact ⟨(closedSpec.mp l).1,(closedSpec.mp l).2.trans uy.le⟩
    · exact ⟨pr q r,(span q r).2.le⟩
  have eq : density (closed u ∪ P) = density (closed u) * density P := prod_union disj
  have d := (densityAnti (closedPrimes y) sub).trans_eq eq
  have a := (closedBounds rs (low.trans uy.le)).1
  have b := (closedBounds rs low).2
  have ep := exp_pos eulerMascheroniConstant
  have up : 0 < u := by linarith only [low]
  have du := (between (closedPrimes u)).1
  have dp := (between pr).1
  apply endRatio xp yp _ (shiftedProduct sz h pr cut).1
  calc
    (1-η)*x ≤ exp eulerMascheroniConstant*y*density (closed y)*x :=
      mul_le_mul_of_nonneg_right a xp.le
    _ ≤ exp eulerMascheroniConstant*y*(density (closed u)*density P)*(u*(1+η)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left d (mul_pos ep yp).le) near xp.le
        (mul_pos (mul_pos ep yp) (mul_pos du dp)).le
    _ = (exp eulerMascheroniConstant*u*density (closed u))*((1+η)*y*density P) := by ring
    _ ≤ (1+η)*((1+η)*y*density P) :=
      mul_le_mul_of_nonneg_right b (mul_pos (mul_pos rightPos yp) dp).le
    _ = (1+η)^2*y*density P := by ring

theorem sieveDensity (rs : Input) (sz : k = 11*2^4079) (h : Partner k g)
    (pr : valid P) (cut : ∀ p ∈ P, Z k < p) (z : ℝ) : Density P g z := by
  have wt (p) (hp : p ∈ P) := partnerRange sz h (cut p hp)
  refine ⟨pr,wt,?_⟩
  intro x y xp xy _
  let H := through P y \ through P x
  have sub : H ⊆ P := fun _ a => (mem_filter.mp (mem_sdiff.mp a).1).1
  have span (p) (hp : p ∈ H) : x ≤ lg p ∧ lg p < y := by
    obtain ⟨a,b⟩ := mem_sdiff.mp hp
    exact ⟨le_of_not_gt fun bad => b (mem_filter.mpr ⟨sub hp,bad⟩),
      (mem_filter.mp a).2⟩
  have a := interval rs sz h (fun p hp => pr p (sub hp))
    (fun p hp => cut p (sub hp)) xp xy span
  have b : survival H g * miss P g x = miss P g y := prod_sdiff (throughSubset P xy)
  have c : 0 ≤ miss P g x := prod_nonneg fun p m =>
    (sub_pos.mpr (wt p (mem_filter.mp m).1).2).le
  rw [← b,← mul_assoc]
  exact le_mul_of_one_le_left c a

theorem blockDensity (rs : Input) (sz : k = 11*2^4079) (h : Partner k g)
    (v : ℕ) (a b : ℝ) : Density (block (Z k) v a b) g b :=
  sieveDensity rs sz h (blockPrimes _ _ _ _) (fun _ hp => (blockSpec.mp hp).2.1) b

#print axioms interval
#print axioms sieveDensity
#print axioms blockDensity
end Gap287.G41.Mertens
