import G41DoubleLayout

/-! The second moment of the unshared multiplicities pays for both copies.
The character comparison then runs over the full common modulus, never over
a moving progression selected separately for each outside label. -/
noncomputable section
namespace Gap287.G41.Double
open Finset MeasureTheory Erdos287 Erdos287.PairPrimeMoment Erdos287.RatioAverage
open scoped Classical SchwartzMap FourierTransform
attribute [local instance] lcmNeZero
set_option maxHeartbeats 1800000

universe u v
variable {I : Type u} {J : Type v} {w : Window} {f : Family I J}
  {D F H U N Rc : ℕ} {P S R B ε κ : ℝ} {β γ : ℕ → ℂ}

def useMean (D N : ℕ) (γ : ℕ → ℂ) (x y : Atom) : ℝ :=
  if delta x y ≤ D then (delta x y:ℝ) * maximal N x.r y.r (common x y) γ else 0

theorem useMean0 (D N : ℕ) (γ : ℕ → ℂ) (x y : Atom) :
    0 ≤ useMean D N γ x y := by
  unfold useMean
  split_ifs
  · exact mul_nonneg (Nat.cast_nonneg _) (maximal0 _ _ _ _ _ (commonPos x y))
  exact le_rfl

theorem guardGcd (U : ℕ) (P : ℝ) :
    (∑ r ∈ guard U P, ∑ t ∈ guard U P, (Nat.gcd r t:ℝ)) ≤
      (U:ℝ)^2 * (1+Real.log U) := by
  simpa using gcdSum (T:=guard U P) (fun r => r)
    (fun _ h => (mem_filter.mp h).1 : ∀ r ∈ guard U P, r ∈ Icc 1 U)
    (show (0:ℝ) ≤ 1 from zero_le_one)
    (fun j _ => by
      rw [marks]
      have t : ((guard U P).filter (fun i => i=j)) ⊆ ({j}:Finset ℕ) :=
        fun i hi => mem_singleton.mpr (mem_filter.mp hi).2
      exact_mod_cast ((card_le_card t).trans_eq (card_singleton j)))

namespace Layout
variable (g : Layout w f D F H U P S R)
include g

theorem sharedMult (d : ℕ) (dp : 0 < d) (q : ℕ) :
    (∑ i ∈ f.outside, mark (g.shared i * d = q)) ≤ P := by
  apply le_trans _ (g.labels (q/d))
  apply sum_le_sum
  intro i _
  apply markImp
  intro e
  rw [← e,Nat.mul_div_cancel _ dp]

theorem innerSum (i : I) (hi : i ∈ f.outside) (A : ℕ → ℕ → ℝ)
    (p : ∀ r ∈ guard U P, ∀ t ∈ guard U P, 0 ≤ A r t) :
    (∑ j ∈ f.inside i, ∑ k ∈ f.inside i, A (f.atom i j).r (f.atom i k).r) ≤
      P^2 * ∑ r ∈ guard U P, ∑ t ∈ guard U P, A r t := by
  let a : J → ℕ := fun j => (f.atom i j).r
  have m : ∀ r ∈ guard U P, (∑ j ∈ f.inside i, mark (a j = r)) ≤ P :=
    fun r _ => g.multiplicity i hi r
  have e : ∀ j ∈ f.inside i, a j ∈ guard U P := fun _ hj => g.guarded hi hj
  calc
    _ ≤ ∑ j ∈ f.inside i, P * ∑ t ∈ guard U P, A (a j) t := by
      exact sum_le_sum fun j hj => sumMapped _ a (A (a j)) e (p _ (e _ hj)) m
    _ ≤ _ := by
      rw [← mul_sum,pow_two,mul_assoc P P]
      exact mul_le_mul_of_nonneg_left (sumMapped _ a (fun r => ∑ t ∈ guard U P, A r t)
        e (fun _ h => sum_nonneg (p _ h)) m) g.p0

def byShared (F H N : ℕ) (P : ℝ) (γ : ℕ → ℂ) (s r t : ℕ) : ℝ :=
  if s * Nat.gcd r t ∈ eligible F H P then
    (Nat.gcd r t:ℝ) * maximal N r t (s * Nat.gcd r t) γ else 0

omit g in
theorem byShared0 (F H N : ℕ) (P : ℝ) (γ : ℕ → ℂ) (s r t : ℕ) :
    0 ≤ byShared F H N P γ s r t := by
  unfold byShared
  split_ifs with h
  · exact mul_nonneg (Nat.cast_nonneg _) (maximal0 _ _ _ _ _
      (mem_Icc.mp (mem_filter.mp h).1).1)
  exact le_rfl

theorem sharedSum (s : Short F Rc H U N P B ε κ β γ)
    (r : ℕ) (hr : r ∈ guard U P) (t : ℕ) :
    (∑ i ∈ f.outside, byShared F H N P γ (g.shared i) r t) ≤
      (Nat.gcd r t:ℝ) * (P * (ratioCost Rc H N P κ * (N:ℝ)^2)) := by
  have dp := Nat.gcd_pos_of_pos_left t (mem_Icc.mp (mem_filter.mp hr).1).1
  have c := sumFibres (T:=f.outside) (eligible F H P)
    (fun i => g.shared i * Nat.gcd r t) (fun q => (Nat.gcd r t:ℝ) * maximal N r t q γ)
    (fun q hq => mul_nonneg (Nat.cast_nonneg _) (maximal0 _ _ _ _ _
      (mem_Icc.mp (mem_filter.mp hq).1).1)) (fun q _ => g.sharedMult _ dp q)
  refine le_trans ?_ (c.trans ?_)
  · apply sum_le_sum
    intro i _
    unfold byShared
    split_ifs <;> exact le_rfl
  rw [← mul_sum,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (s.sum hr t) g.p0)
    (Nat.cast_nonneg _)

theorem transfer (s : Short F Rc H U N P B ε κ β γ) :
    (∑ t ∈ f.indices, useMean D N γ (f.fst t) (f.snd t)) ≤
      P^2 * (((U:ℝ)^2*P) * (P*(ratioCost Rc H N P κ * (N:ℝ)^2))) := by
  let A : I → ℕ → ℕ → ℝ := fun i => byShared F H N P γ (g.shared i)
  have p (i : I) (r t : ℕ) : 0 ≤ A i r t := byShared0 _ _ _ _ _ _ _ _
  rw [f.sumReal]
  calc
    _ ≤ ∑ i ∈ f.outside, P^2 * ∑ r ∈ guard U P, ∑ t ∈ guard U P, A i r t := by
      apply sum_le_sum
      intro i hi
      apply le_trans _ (g.innerSum i hi (A i) (fun r _ t _ => p i r t))
      apply sum_le_sum
      intro j hj
      apply sum_le_sum
      intro k hk
      have ht : (⟨i,j,k⟩ : Index I J) ∈ f.indices := f.mem.mpr ⟨hi,hj,hk⟩
      unfold useMean
      split_ifs with z
      · have h := g.small ht z
        rw [g.sharedEq ht] at h ⊢
        unfold A byShared
        change g.shared i * Nat.gcd (f.atom i j).r (f.atom i k).r ∈ eligible F H P at h
        rw [ite_eq_left h]
        exact le_rfl
      exact p i _ _
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      have b : 0 ≤ P*(ratioCost Rc H N P κ * (N:ℝ)^2) := by
        have pp := g.p0
        have kp := s.kp
        unfold ratioCost
        positivity
      apply le_trans _ (mul_le_mul_of_nonneg_right ((guardGcd U P).trans
        (mul_le_mul_of_nonneg_left g.lg (sq_nonneg _))) b)
      rw [sum_comm,sum_mul]
      apply sum_le_sum
      intro r hr
      rw [sum_comm,sum_mul]
      exact sum_le_sum fun t _ => g.sharedSum s r hr t

#print axioms sharedSum
#print axioms transfer
end Layout
end Gap287.G41.Double
