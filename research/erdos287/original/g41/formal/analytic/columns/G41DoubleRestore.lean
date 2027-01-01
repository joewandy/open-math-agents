import G41DoubleChars
import G41DoublePairs

/-! Restoration of the ordinary short coefficients takes place only in the
zero mode at small intersection. The cost uses their ordinary second moments,
and in particular is independent of the truncation height B. -/
noncomputable section
namespace Gap287.G41.Double
open Finset MeasureTheory Erdos287 Erdos287.PairPrimeMoment Erdos287.RatioAverage
open scoped Classical SchwartzMap FourierTransform
attribute [local instance] lcmNeZero
set_option maxHeartbeats 1800000

open _root_.BombieriVinogradov.VaughanMeanValue

def guard (R : ℕ) (P : ℝ) : Finset ℕ :=
  (Icc 1 R).filter fun r => (r.divisors.card:ℝ) ≤ P

def snorm (N : ℕ) (a : ℕ → ℂ) := Real.sqrt (coefficientMass a N)

def flipStar (a : ℕ → ℂ) (n : ℕ) := star (a n)

def both (N r t q : ℕ) (a : ℕ → ℂ) (ρ : (ZMod q)ˣ) :=
  ratioError (Icc 1 N) (Icc 1 N) (coprimeCoefficient r a)
    (coprimeCoefficient t (flipStar a)) q ρ

def maximal (N r t q : ℕ) (a : ℕ → ℂ) :=
  maximalRatioError (coprimeCoefficient r a)
    (coprimeCoefficient t (flipStar a)) N q

structure Short (F Rc H R N : ℕ) (P B ε κ : ℝ) (β γ : ℕ → ℂ) : Prop where
  pp : 1 ≤ P
  bp : 0 ≤ B
  ep : 0 ≤ ε
  kp : 0 ≤ κ
  np : 1 ≤ N
  rc : 1 ≤ Rc
  rh : Rc ≤ H
  hn : H ≤ N
  lg : 1+Real.log H ≤ P
  bounded : ∀ n ∈ Icc 1 N, ‖β n‖ ≤ B
  cut : ∀ n ∈ Icc 1 N, ‖β n‖ ≤ ‖γ n‖
  mass : snorm N γ ≤ P*Real.sqrt N
  removed : snorm N (β-γ) ≤ ε*Real.sqrt N
  low : ∀ r ∈ guard R P, Low F Rc H N P κ (coprimeCoefficient r γ)

variable {N r t q F Rc H R : ℕ} {P B ε κ : ℝ} {β γ : ℕ → ℂ}

theorem masked (r : ℕ) (a : ℕ → ℂ) (n : ℕ) :
    ‖coprimeCoefficient r a n‖ ≤ ‖a n‖ := by
  unfold coprimeCoefficient
  split_ifs
  · exact le_rfl
  · rw [norm_zero]
    exact norm_nonneg _

theorem snorm_mono {a b : ℕ → ℂ} (h : ∀ n ∈ Icc 1 N, ‖a n‖ ≤ ‖b n‖) :
    snorm N a ≤ snorm N b := by
  apply Real.sqrt_le_sqrt
  exact sum_le_sum fun n hn => pow_le_pow_left₀ (norm_nonneg _) (h n hn) _

theorem snorm_mask (N r : ℕ) (a : ℕ → ℂ) :
    snorm N (coprimeCoefficient r a) ≤ snorm N a :=
  snorm_mono fun n _ => masked r a n

theorem snorm_star (N r : ℕ) (a : ℕ → ℂ) :
    snorm N (coprimeCoefficient r (flipStar a)) ≤ snorm N a :=
  snorm_mono fun n _ => (masked r (flipStar a) n).trans_eq (norm_star (a n))

theorem l1 (N : ℕ) (a : ℕ → ℂ) : coefficientL1 a N ≤ Real.sqrt N * snorm N a := by
  calc
    _ = ∑ n ∈ Icc 1 N, (1:ℝ) * ‖a n‖ := by simp [coefficientL1]
    _ ≤ Real.sqrt (∑ _ ∈ Icc 1 N, (1:ℝ)^2) *
        Real.sqrt (∑ n ∈ Icc 1 N, ‖a n‖^2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = _ := by simp [snorm,coefficientMass]

theorem maximal0 (N r t q : ℕ) (a : ℕ → ℂ) (qp : 0 < q) :
    0 ≤ maximal N r t q a := by
  let : NeZero q := ⟨qp.ne'⟩
  exact maximalRatioError_nonneg _ _ _ _

theorem Short.sum (s : Short F Rc H R N P B ε κ β γ) (hr : r ∈ guard R P) (t : ℕ) :
    (∑ q ∈ eligible F H P, maximal N r t q γ) ≤ ratioCost Rc H N P κ * (N:ℝ)^2 := by
  have rt := (snorm_star N t γ).trans s.mass
  refine ratioEstimate s.np s.rc s.rh (zero_le_one.trans s.pp) s.kp
    s.lg (s.low r hr) ?_ ((snorm_mask N r γ).trans s.mass) rt
  apply (l1 _ _).trans
  exact (mul_le_mul_of_nonneg_left rt (Real.sqrt_nonneg _)).trans_eq
    (by rw [mul_left_comm,Real.mul_self_sqrt (by positivity)])

theorem ratioSplit (s t : Finset ℕ) (a b c d : ℕ → ℂ) (ρ : (ZMod q)ˣ) :
    ratioError s t a b q ρ =
      ratioError s t c d q ρ + ratioError s t (a-c) b q ρ +
        ratioError s t c (b-d) q ρ := by
  have left : ratioSum s t (a-c) b q ρ = ratioSum s t a b q ρ - ratioSum s t c b q ρ := by
    unfold ratioSum
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    simp only [Pi.sub_apply]
    split_ifs <;> ring
  have right : ratioSum s t c (b-d) q ρ = ratioSum s t c b q ρ - ratioSum s t c d q ρ := by
    unfold ratioSum
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    simp only [Pi.sub_apply]
    split_ifs <;> ring
  have cm (u : Finset ℕ) (a c : ℕ → ℂ) :
      coprimeMass u (a-c) q = coprimeMass u a q - coprimeMass u c q := by
    unfold coprimeMass
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    simp only [Pi.sub_apply]
    split_ifs <;> ring
  unfold ratioError
  rw [left,right,cm,cm]
  ring

theorem Short.restored (s : Short F Rc H R N P B ε κ β γ)
    (hq : q ∈ eligible F H P) (r t : ℕ) (ρ : (ZMod q)ˣ) :
    ‖both N r t q β ρ‖ ≤ maximal N r t q γ + 6*P^2*ε*N^2/q := by
  obtain ⟨qH,-,tq⟩ := mem_filter.mp hq
  obtain ⟨qp,qu⟩ := mem_Icc.mp qH
  let : NeZero q := ⟨Nat.ne_of_gt qp⟩
  have pp := zero_le_one.trans s.pp
  have ep := s.ep
  have lm : snorm N (coprimeCoefficient r β - coprimeCoefficient r γ) ≤ ε*Real.sqrt N := by
    apply le_trans _ s.removed
    apply snorm_mono
    intro n _
    simp only [Pi.sub_apply,coprimeCoefficient]
    split_ifs
    · exact le_rfl
    · rw [sub_self,norm_zero]
      exact norm_nonneg _
  have rm : snorm N (coprimeCoefficient t (flipStar β) - coprimeCoefficient t (flipStar γ)) ≤
      ε*Real.sqrt N := by
    apply le_trans _ s.removed
    apply snorm_mono
    intro n _
    simp only [Pi.sub_apply,coprimeCoefficient,flipStar]
    split_ifs
    · rw [← star_sub,norm_star]
    · rw [sub_self,norm_zero]
      exact norm_nonneg _
  have l := (snorm_mask N r γ).trans s.mass
  have m := (snorm_star N t β).trans ((snorm_mono s.cut).trans s.mass)
  let A := 3*(N:ℝ)*P/q
  have st : 3*(N:ℝ)*q.divisors.card/q ≤ A := by unfold A; gcongr
  have ap : 0 ≤ A := by unfold A; positivity
  unfold both
  rw [ratioSplit _ _ _ _ (coprimeCoefficient r γ) (coprimeCoefficient t (flipStar γ))]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) le_rfl).trans
  rw [add_assoc]
  apply add_le_add (norm_ratioError_le_maximal _ _ N q ρ)
  calc
    _ ≤ A * (ε*Real.sqrt N * (P*Real.sqrt N)) + A * (P*Real.sqrt N * (ε*Real.sqrt N)) := by
      apply add_le_add
      · apply (ratioError_norm_schur N q qp (qu.trans s.hn) ρ _ _).trans
        exact mul_le_mul st (mul_le_mul lm m (Real.sqrt_nonneg _) (by positivity))
          (by positivity) ap
      apply (ratioError_norm_schur N q qp (qu.trans s.hn) ρ _ _).trans
      exact mul_le_mul st (mul_le_mul l rm (Real.sqrt_nonneg _) (by positivity))
        (by positivity) ap
    _ = _ := by
      rw [mul_comm (P*Real.sqrt N) (ε*Real.sqrt N),
          show ε*Real.sqrt N * (P*Real.sqrt N) = ε*P*N by
            rw [show ε*Real.sqrt N * (P*Real.sqrt N) = ε*P*Real.sqrt N^2 by ring,
              Real.sq_sqrt (by positivity)]]
      unfold A
      ring

#print axioms Short.sum
#print axioms Short.restored
end Gap287.G41.Double
