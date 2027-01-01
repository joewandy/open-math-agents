import G41DoubleRounding
import G41DoubleCount
import Erdos287.RatioAverage.LowConductors
import Erdos287.RootDistributionReduction.PrefixZeroMode.MaskMaximal

/-! A conductor estimate with a fixed excluded modulus. Small conductors are
bounded only at moduli coprime to F. The unrestricted large sieve is used for
the other part after a nonnegative extension of its absolute majorant. -/
noncomputable section
namespace Gap287.G41.Double
open Finset MeasureTheory Erdos287 Erdos287.PairPrimeMoment Erdos287.RatioAverage
open scoped Classical SchwartzMap FourierTransform
attribute [local instance] lcmNeZero
set_option maxHeartbeats 1800000

open _root_.BombieriVinogradov.LargeSieve
open _root_.BombieriVinogradov.VaughanMeanValue

def eligible (F H : ℕ) (P : ℝ) : Finset ℕ :=
  (Icc 1 H).filter fun h => h.Coprime F ∧ (h.divisors.card:ℝ) ≤ P

def Low (F Rc H N : ℕ) (P κ : ℝ) (a : ℕ → ℂ) : Prop :=
  ∀ (r : ℕ) [NeZero r], r ≤ Rc → r.Coprime F →
    ∀ χ : DirichletCharacter ℂ r, χ ≠ 1 →
      ∀ d ∈ Icc 1 H, (d.divisors.card:ℝ) ≤ P →
        ‖characterSum (Icc 1 N) (fun n => if n.Coprime d then a n else 0) χ‖ ≤ κ*N

def piece (a b : ℕ → ℂ) (N q r : ℕ) : ℝ :=
  nonprincipalPrimitiveProductNorm
    (fun n => if n.Coprime (q/r) then a n else 0)
    (fun n => if n.Coprime (q/r) then b n else 0) N r / q.totient

variable {P κ : ℝ} {N F H Rc q r : ℕ} {a b : ℕ → ℂ}

theorem tau_of_dvd {d : ℕ} (qp : 0 < q) (dvd : d ∣ q) (t : (q.divisors.card:ℝ) ≤ P) :
    (d.divisors.card:ℝ) ≤ P := by
  have sub : d.divisors ⊆ q.divisors := fun _ h =>
    Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors h).trans dvd,qp.ne'⟩
  exact (Nat.cast_le.mpr (card_le_card sub)).trans t

theorem piece0 (a b : ℕ → ℂ) (N q r : ℕ) : 0 ≤ piece a b N q r :=
  div_nonneg (nonprincipalPrimitiveProductNorm_nonneg _ _ N r) (Nat.cast_nonneg _)

theorem pieceSmall (pp : 0 ≤ P) (kp : 0 ≤ κ) (hχ : Low F Rc H N P κ a)
    (l1 : coefficientL1 b N ≤ P*N) (hq : q ∈ eligible F H P) (hr : r ∈ q.divisors)
    (cut : r ≤ Rc) :
    piece a b N q r ≤ (Rc:ℝ) * (κ*N * (P*N)) * (P/q) := by
  obtain ⟨qH,qF,t⟩ := mem_filter.mp hq
  obtain ⟨qp,qu⟩ := mem_Icc.mp qH
  have rp := Nat.pos_of_mem_divisors hr
  have dvd := Nat.dvd_of_mem_divisors hr
  let : NeZero r := ⟨rp.ne'⟩
  have dH : q/r ∈ Icc 1 H := mem_Icc.mpr
    ⟨Nat.div_pos (Nat.le_of_dvd qp dvd) rp,(Nat.div_le_self q r).trans qu⟩
  have td := tau_of_dvd qp (Nat.div_dvd_of_dvd dvd) t
  have hc : ((primitiveCharacters r).erase 1).card ≤ Rc := by
    calc
      _ ≤ Fintype.card (DirichletCharacter ℂ r) := card_le_univ _
      _ = r.totient := by
        rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ r]
      _ ≤ _ := (Nat.totient_le r).trans cut
  unfold piece
  rw [div_eq_mul_inv]
  apply mul_le_mul _ (invPhi qp (by exact_mod_cast qp : (0:ℝ) < q) le_rfl t)
    (by positivity) (by positivity)
  calc
    _ ≤ ∑ _ ∈ (primitiveCharacters r).erase 1, κ*N * (P*N) := by
      apply sum_le_sum
      intro χ hχ'
      exact mul_le_mul
        (hχ r cut (qF.of_dvd_left dvd) χ (mem_erase.mp hχ').1 _ dH td)
        ((norm_characterSum_coprime_le_L1 b N (q/r) χ⁻¹).trans l1)
        (norm_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

def largePiece (a b : ℕ → ℂ) (N Rc q : ℕ) : ℝ :=
  ∑ r ∈ q.divisors, if Rc < r then piece a b N q r else 0

theorem largePiece0 (a b : ℕ → ℂ) (N Rc q : ℕ) :
    0 ≤ largePiece a b N Rc q := by
  apply sum_nonneg
  intro r _
  split_ifs
  · exact piece0 _ _ _ _ _
  · exact le_rfl

theorem ratioSingle (pp : 0 ≤ P) (kp : 0 ≤ κ) (hχ : Low F Rc H N P κ a)
    (l1 : coefficientL1 b N ≤ P*N) (hq : q ∈ eligible F H P) :
    maximalRatioError a b N q ≤
      (P^3 * ((Rc:ℝ)*κ) * N^2) * (q:ℝ)⁻¹ + largePiece a b N Rc q := by
  have qp := (mem_Icc.mp (mem_filter.mp hq).1).1
  let : NeZero q := ⟨Nat.ne_of_gt qp⟩
  unfold maximalRatioError
  apply ciSup_le
  intro ρ
  apply (norm_ratioError_le_nonprincipal _ _ a b q ρ).trans
  rw [nonprincipal_bilinear_conductor_reduction,sum_div]
  let A : ℝ := (Rc:ℝ) * (κ*N * (P*N)) * (P/q)
  calc
    _ ≤ ∑ r ∈ q.divisors, (A + if Rc < r then piece a b N q r else 0) := by
      apply sum_le_sum
      intro r hr
      by_cases c : Rc < r
      · rw [ite_eq_left c]
        exact le_add_of_nonneg_left (show 0 ≤ A by unfold A; positivity)
      rw [ite_eq_right c, add_zero]
      exact pieceSmall pp kp hχ l1 hq hr (not_lt.mp c)
    _ = (q.divisors.card:ℝ) * A + largePiece a b N Rc q := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul]
      rfl
    _ ≤ P*A + largePiece a b N Rc q := add_le_add
      (mul_le_mul_of_nonneg_right (mem_filter.mp hq).2.2 (by unfold A; positivity)) le_rfl
    _ = _ := by unfold A; ring

theorem ratioRestricted (pp : 0 ≤ P) (kp : 0 ≤ κ) (hχ : Low F Rc H N P κ a)
    (l1 : coefficientL1 b N ≤ P*N) :
    (∑ q ∈ eligible F H P, maximalRatioError a b N q) ≤
      (P^3 * ((Rc:ℝ)*κ) * N^2) * (1+Real.log H) + highConductorRatioMean a b N Rc H := by
  apply (sum_le_sum (fun q hq => ratioSingle pp kp hχ l1 hq)).trans
  rw [sum_add_distrib,← mul_sum]
  have sub : eligible F H P ⊆ Icc 1 H := filter_subset _ _
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans (harmonic H)
  exact sum_le_sum_of_subset_of_nonneg (f:=largePiece a b N Rc) sub
    (fun q _ _ => largePiece0 a b N Rc q)

def ratioCost (Rc H N : ℕ) (P κ : ℝ) : ℝ :=
  P^4 * ((Rc:ℝ)*κ + 72*((Rc:ℝ)⁻¹ + (H:ℝ)/N))

theorem ratioEstimate (np : 1 ≤ N) (rc : 1 ≤ Rc) (rh : Rc ≤ H)
    (pp : 0 ≤ P) (kp : 0 ≤ κ) (lg : 1+Real.log H ≤ P)
    (hχ : Low F Rc H N P κ a) (l1 : coefficientL1 b N ≤ P*N)
    (l2 : Real.sqrt (coefficientMass a N) ≤ P*Real.sqrt N)
    (l2' : Real.sqrt (coefficientMass b N) ≤ P*Real.sqrt N) :
    (∑ q ∈ eligible F H P, maximalRatioError a b N q) ≤
      ratioCost Rc H N P κ * (N:ℝ)^2 := by
  have log0 : 0 ≤ 1+Real.log H := add_nonneg zero_le_one
    (Real.log_nonneg (by exact_mod_cast rc.trans rh))
  apply (ratioRestricted pp kp hχ l1).trans
  calc
    _ ≤ (P^3 * ((Rc:ℝ)*κ) * N^2) * P + P^2 *
      ((36 * (P * Real.sqrt N) * (P * Real.sqrt N)) *
          (2 * (N : ℝ) / Rc + 2 * H)) := by
      apply add_le_add (mul_le_mul_of_nonneg_left lg (by positivity))
      apply (highConductorRatioMean_le a b N Rc H rc rh).trans
      gcongr
    _ = _ := by
      have n0 : (N:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt np)
      unfold ratioCost
      rw [show 36 * (P * Real.sqrt N) * (P * Real.sqrt N) = 36 * P^2 * N by
        rw [show 36 * (P * Real.sqrt N) * (P * Real.sqrt N) =
          36 * P^2 * Real.sqrt N ^ 2 by ring,Real.sq_sqrt (by positivity)]]
      field_simp
      ring

#print axioms ratioEstimate
end Gap287.G41.Double
