import G41DoubleTransfer
import G41DoubleFilter

/-! The actual mean and both mixed means must cancel before taking an
absolute bound. The lost actual mean is restored separately, including
the case when the full intersection is longer than the short side. -/
noncomputable section
namespace Gap287.G41.Double
open Finset MeasureTheory Erdos287 Erdos287.PairPrimeMoment Erdos287.RatioAverage
open scoped Classical SchwartzMap FourierTransform
attribute [local instance] lcmNeZero
set_option maxHeartbeats 1800000

universe u v
variable {I : Type u} {J : Type v} {w : Window} {f : Family I J}
  {D F H U N Rc : ℕ} {P S R B ε κ : ℝ} {β γ : ℕ → ℂ}

theorem mainEq {x y : Atom} (e : x.s = y.s) (w : Window) (N : ℕ) (β : ℕ → ℂ) :
    main w N β x y =
      (period x y:ℂ)⁻¹*w.vol * both N x.r y.r (common x y) β (ratio x y) := by
  have dv : x.s ∣ common x y := by rw [commonEq e]; exact dvd_mul_right _ _
  have z := ratioError_common_coprime_masks (Icc 1 N) (Icc 1 N) β (flipStar β)
    x.r y.r x.s (common x y) dv (ratio x y)
  rw [Nat.mul_comm x.r, Nat.mul_comm y.r] at z
  unfold main both
  congr 1
  change ratioError _ _ (coprimeCoefficient (x.s*x.r) β)
    (coprimeCoefficient (y.s*y.r) (flipStar β)) (common x y) (ratio x y) = _
  rw [← e]
  exact z

theorem matchRelation {x y : Atom} {m n : ℕ} (h : Match x y m n) :
    relation (common x y) x.c y.c m n :=
  ⟨h.1.of_dvd_right (Nat.gcd_dvd_left _ _),h.2.2⟩

theorem lostSmall {x y : Atom} (N : ℕ) (dp : 0 < D) (z : delta x y ≤ D) :
    lost D N x y ≤ smallBill D N (common x y) := by
  apply le_trans _ (smallPairs N D dp
    (x.unit.of_dvd_right (show common x y ∣ x.s*x.r from Nat.gcd_dvd_left x.q y.q)) y.c)
  apply sum_le_sum
  intro m _
  apply sum_le_sum
  intro n _
  exact markImp fun h => ⟨matchRelation h.2,h.1.resolve_left (not_lt.mpr z)⟩

theorem lostAll (x y : Atom) (D N : ℕ) : lost D N x y ≤ allBill N (common x y) := by
  apply le_trans _ (allPairs N
    (x.unit.of_dvd_right (show common x y ∣ x.s*x.r from Nat.gcd_dvd_left x.q y.q)) y.c)
  apply sum_le_sum
  intro m _
  apply sum_le_sum
  intro n _
  exact markImp fun h => matchRelation h.2

def meanA (D N : ℕ) (P S B ε : ℝ) : ℝ :=
  6*P^2*ε*N^2/S + B^2 * (smallBill D N S + 2*N)

def meanB (N : ℕ) (P S B : ℝ) : ℝ := B^2 * ((2+P)*N^2/S)

theorem meanA0 (D N : ℕ) (P B : ℝ) (sp : 0 ≤ S) (ep : 0 ≤ ε) :
    0 ≤ meanA D N P S B ε := add_nonneg (by positivity)
    (mul_nonneg (sq_nonneg _) (add_nonneg (smallBill0 _ _ sp) (by positivity)))

theorem meanB0 (N : ℕ) (B : ℝ) (sp : 0 ≤ S) (pp : 0 ≤ P) : 0 ≤ meanB N P S B := by
  unfold meanB
  positivity

theorem bothElementary (s : Short F Rc H U N P B ε κ β γ)
    (x y : Atom) (tc : ((common x y).divisors.card:ℝ) ≤ P) :
    ‖both N x.r y.r (common x y) β (ratio x y)‖ + B^2*lost D N x y ≤
      B^2 * ((2+P)*N^2/(common x y) + 2*N) := by
  apply le_trans (add_le_add
    (ratioError_norm_elementary N (common x y) (commonPos _ _) (ratio x y)
      (coprimeCoefficient x.r β) (coprimeCoefficient y.r (flipStar β)) s.bp s.bp
      (fun n hn => (masked _ _ _).trans (s.bounded n hn))
      (fun n hn => (masked _ _ _).trans ((norm_star (β n)).le.trans (s.bounded n hn))))
    (mul_le_mul_of_nonneg_left (lostAll x y D N) (sq_nonneg B)))
  calc
    _ ≤ B*B * ((N:ℝ) * ((N:ℝ)/common x y+1) + N^2*(P/common x y)) +
        B^2*allBill N (common x y) := by
      have bp := s.bp
      gcongr
    _ = _ := by unfold allBill; ring

namespace Layout
variable (g : Layout w f D F H U P S R)
include g

theorem between {t : Index I J} (ht : t ∈ f.indices) :
    S ≤ (common (f.fst t) (f.snd t):ℝ) := by
  exact (le_mul_of_one_le_right g.spos.le (show (1:ℝ) ≤ delta (f.fst t) (f.snd t) by
    exact_mod_cast (show 1 ≤ delta (f.fst t) (f.snd t) from deltaPos _ _))).trans (g.lowerCommon ht)

theorem pairPrice (s : Short F Rc H U N P B ε κ β γ) {t : Index I J} (ht : t ∈ f.indices) :
    let x := f.fst t
    let y := f.snd t
    (delta x y:ℝ) * (‖both N x.r y.r (common x y) β (ratio x y)‖ + B^2 * lost D N x y) ≤
      useMean D N γ x y + (delta x y:ℝ) * meanA D N P S B ε +
        mark (D < delta x y) * meanB N P S B := by
  intro x y
  have ep := s.ep
  have pp := g.p0
  have sp := g.spos
  have q := g.between ht
  by_cases z : delta x y ≤ D
  · have l := (lostSmall N g.dp z).trans (smallBillAnti _ _ sp q)
    have r := (s.restored (g.small ht z) x.r y.r (ratio x y)).trans
      (add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) sp q))
    rw [useMean,ite_eq_left z,mark,ite_eq_right (not_lt.mpr z),zero_mul,add_zero,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply (add_le_add r (mul_le_mul_of_nonneg_left l (sq_nonneg B))).trans
    rw [add_assoc]
    exact add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (by positivity)) (sq_nonneg _)))
  have p := lt_of_not_ge z
  rw [useMean,ite_eq_right z,zero_add,mark,ite_eq_left p,one_mul]
  have tc := tau_of_dvd x.qp (show common x y ∣ x.q from Nat.gcd_dvd_left _ _)
    (g.cap _ (f.mem.mp ht).1 _ (f.mem.mp ht).2.1)
  apply (mul_le_mul_of_nonneg_left (bothElementary (D:=D) s x y tc)
    (Nat.cast_nonneg (delta x y))).trans
  have a : B^2*(2*N) ≤ meanA D N P S B ε := by
    unfold meanA
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (smallBill0 _ _ sp.le))
      (sq_nonneg B)).trans (le_add_of_nonneg_left (by positivity))
  have c : (delta x y:ℝ) * (B^2 * ((2+P)*N^2/common x y)) ≤ meanB N P S B := by
    have cp : 0 < (common x y:ℝ) := by exact_mod_cast commonPos x y
    rw [meanB,← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ cp sp]
    exact (show (delta x y:ℝ) * (B^2 * ((2+P)*N^2)) * S =
      B^2 * ((2+P)*N^2) * (S*delta x y) by ring).trans_le
      (mul_le_mul_of_nonneg_left (g.lowerCommon ht) (by positivity))
  rw [mul_add,mul_add,add_comm]
  exact add_le_add (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg _)) c

theorem meanPoint (s : Short F Rc H U N P B ε κ β γ) {t : Index I J} (ht : t ∈ f.indices) :
    let x := f.fst t
    let y := f.snd t
    ‖main w N β x y‖ + B^2 * ((w.M*w.C/period x y)*lost D N x y) ≤
      scale w.M P S R * (useMean D N γ x y + (delta x y:ℝ) * meanA D N P S B ε +
        mark (D < delta x y) * meanB N P S B) := by
  intro x y
  rw [mainEq (g.same ht),norm_mul]
  apply (add_le_add (mul_le_mul_of_nonneg_right (unitVolume w x y) (norm_nonneg _))
    le_rfl).trans
  rw [mul_left_comm (B^2),← mul_add]
  apply (mul_le_mul_of_nonneg_right (g.volume ht) (add_nonneg (norm_nonneg _)
    (mul_nonneg (sq_nonneg _) (lostNonneg _ _ _ _)))).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (g.pairPrice s ht) g.scale0

def meanCost (D U N Rc H : ℕ) (M P S R B ε κ : ℝ) :=
  scale M P S R * (P^2 * (((U:ℝ)^2*P)*(P*(ratioCost Rc H N P κ * (N:ℝ)^2))) +
    (S*P*((P*U)^2*P))*meanA D N P S B ε + (S*P*((P*U)^2/D))*meanB N P S B)

theorem means (s : Short F Rc H U N P B ε κ β γ) :
    (∑ t ∈ f.indices, (‖main w N β (f.fst t) (f.snd t)‖ +
        B^2 * ((w.M*w.C/period (f.fst t) (f.snd t))*lost D N (f.fst t) (f.snd t)))) ≤
      meanCost D U N Rc H w.M P S R B ε κ := by
  apply (sum_le_sum (fun _ ht => g.meanPoint s ht)).trans
  simp only [← mul_sum,sum_add_distrib,← sum_mul]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (g.transfer s)
      (mul_le_mul_of_nonneg_right g.sumDelta (meanA0 _ _ _ _ g.spos.le s.ep)))
      (mul_le_mul_of_nonneg_right g.sumBig (meanB0 _ _ g.spos.le g.p0))) g.scale0

#print axioms pairPrice
#print axioms means
end Layout
end Gap287.G41.Double
