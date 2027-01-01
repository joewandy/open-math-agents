import G41Odds
import G41RootDefs

/-! Condition on the auxiliary root assignments before averaging a partner
sieve. Assignments on a partner prime force its hit indicator to zero. -/
noncomputable section
namespace Gap287.G41.Word
open Finset Rosser
open scoped Classical
set_option maxHeartbeats 2000000

abbrev mean := Roots.mean

def avoid (Q : Finset ℕ) (p : ℕ) : ℝ := if p ∈ Q then 0 else Odds.prior p

variable {A : Finset (ℕ × ℕ)} {P H Q : Finset ℕ}
variable {up : Bool} {D : ℝ} {l : List ℕ}

theorem project (inj : Set.InjOn Prod.fst (↑A : Set (ℕ × ℕ))) (H : Finset ℕ) :
    mean A H = ∏ p ∈ A.image Prod.fst, if p ∈ H then (0:ℝ) else 1/((p:ℝ)-2) := by
  rw [prod_image inj]
  rfl

theorem conditionalPrior (p : ℕ) (big : 2 < p) :
    (1-Odds.prior p)*(1/((p:ℝ)-2)) = Odds.prior p := by
  have t : (2:ℝ) < p := by exact_mod_cast big
  have a : 0 < (p:ℝ)-1 := by linarith
  have b : 0 < (p:ℝ)-2 := by linarith
  unfold Odds.prior
  field_simp
  ring

theorem specify (sub : Q ⊆ P) (big : ∀ p ∈ P, 2 < p) (H : Finset ℕ) :
    Odds.prob P Odds.prior H *
      (∏ p ∈ Q, if p ∈ H then (0:ℝ) else 1/((p:ℝ)-2)) =
    (∏ p ∈ Q, Odds.prior p) * Odds.prob P (avoid Q) H := by
  by_cases d : Disjoint Q H
  · have sub' : Q ⊆ P \ H := subset_sdiff.mpr ⟨sub,d⟩
    have hp : (∏ p ∈ H, avoid Q p) = ∏ p ∈ H, Odds.prior p :=
      prod_congr rfl fun _ h => if_neg (disjoint_right.mp d h)
    have other : (∏ p ∈ (P \ H) \ Q, (1-avoid Q p)) =
        ∏ p ∈ (P \ H) \ Q, (1-Odds.prior p) :=
      prod_congr rfl fun p h => by rw [avoid,if_neg (mem_sdiff.mp h).2]
    have blank : (∏ p ∈ Q, (1-avoid Q p)) = 1 :=
      prod_eq_one fun p h => by rw [avoid,if_pos h,sub_zero]
    have t : (∏ p ∈ Q, (1-Odds.prior p)) *
        (∏ p ∈ Q, if p ∈ H then (0:ℝ) else 1/((p:ℝ)-2)) = ∏ p ∈ Q, Odds.prior p := by
      rw [← prod_mul_distrib]
      apply prod_congr rfl
      intro p hp'
      rw [if_neg (disjoint_left.mp d hp'),conditionalPrior p (big p (sub hp'))]
    rw [Odds.prob,Odds.prob,hp,← prod_sdiff sub',← prod_sdiff sub',other,blank]
    rw [mul_assoc,mul_assoc,t]
    ring
  obtain ⟨p,hq,hh⟩ := not_disjoint_iff.mp d
  have zero : (∏ p ∈ Q, if p ∈ H then (0:ℝ) else 1/((p:ℝ)-2)) = 0 :=
    prod_eq_zero hq (if_pos hh)
  have conflict : (∏ p ∈ H, avoid Q p) = 0 := prod_eq_zero hh (if_pos hq)
  rw [zero,mul_zero,Odds.prob,conflict,zero_mul,mul_zero]

theorem conflict (Q : Finset ℕ) (h : l ∈ rules P up D) :
    word (avoid Q) l = if Disjoint Q l.toFinset then word Odds.prior l else 0 := by
  have unique : l.Nodup := (ruleSpec.mp h).2.1.imp fun a => ne_of_gt a
  rw [word,word,← List.prod_toFinset _ unique,← List.prod_toFinset _ unique]
  split
  next d =>
    congr 1
    exact prod_congr rfl fun _ hp => if_neg (disjoint_right.mp d hp)
  next d =>
    obtain ⟨p,hq,hl⟩ := not_disjoint_iff.mp d
    have zero : (∏ p ∈ l.toFinset, avoid Q p) = 0 := prod_eq_zero hl (if_pos hq)
    rw [zero,mul_zero]

theorem block (inj : Set.InjOn Prod.fst (↑A : Set (ℕ × ℕ))) (sub : A.image Prod.fst ⊆ P)
    (big : ∀ p ∈ P, 2 < p) (up : Bool) (D : ℝ) :
    (∑ H ∈ P.powerset, Odds.prob P Odds.prior H * mean A H * weight P up D (Odds.flag H)) =
      ∑ l ∈ rules P up D, if Disjoint (A.image Prod.fst) l.toFinset then
        (∏ p ∈ A.image Prod.fst, Odds.prior p) * word Odds.prior l else 0 := by
  simp only [project inj,specify sub big,mul_assoc,← mul_sum,Odds.mean]
  rw [weight,mul_sum]
  apply sum_congr rfl
  intro l h
  rw [conflict _ h]
  split <;> simp

#print axioms project
#print axioms conditionalPrior
#print axioms specify
#print axioms conflict
#print axioms block
end Gap287.G41.Word
