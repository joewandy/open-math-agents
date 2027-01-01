import G41RosserTree
import Mathlib.Data.Nat.Totient

/-! Distinct retained words give distinct squarefree moduli. The strict
cubic tests control the entire word, including an untested final prime. -/
noncomputable section
namespace Gap287.G41.Word
open Finset Rosser Real
set_option maxHeartbeats 2000000

variable {P : Finset ℕ} {l : List ℕ} {D : ℝ} {up : Bool}

theorem subset (h : l ∈ rules P up D) : l.toFinset ⊆ P :=
  fun _ hp => (ruleSpec.mp h).1 _ (List.mem_toFinset.mp hp)

theorem unique (h : l ∈ rules P up D) : l.Nodup :=
  (ruleSpec.mp h).2.1.imp fun hp => ne_of_gt hp

theorem product (h : l ∈ rules P up D) : l.prod = ∏ p ∈ l.toFinset, p := by
  have t := List.prod_toFinset (fun p => p) (unique h)
  simpa using t.symm

theorem primes (pr : Primes P) (h : l ∈ rules P up D) : Primes l.toFinset :=
  fun _ hp => pr _ (subset h hp)

theorem factors (pr : Primes P) (h : l ∈ rules P up D) : l.prod.primeFactors = l.toFinset := by
  rw [product h,Nat.primeFactors_prod (primes pr h)]

theorem injective (P : Finset ℕ) (up : Bool) (D : ℝ) :
    Set.InjOn (List.toFinset : List ℕ → Finset ℕ) (↑(rules P up D)) := by
  intro x hx y hy h
  apply (ruleSpec.mp hx).2.1.sortedGT.eq_of_mem_iff (ruleSpec.mp hy).2.1.sortedGT
  intro p
  rw [← List.mem_toFinset,← List.mem_toFinset,h]

theorem modulusInjective (pr : Primes P) (up : Bool) (D : ℝ) :
    Set.InjOn (List.prod : List ℕ → ℕ) (↑(rules P up D)) := by
  intro x hx y hy h
  apply injective P up D hx hy
  rw [← factors pr hx,← factors pr hy,h]

theorem squarefreeProduct (pr : Primes P) : Squarefree (∏ p ∈ P, p) := by
  induction P using Finset.induction_on with
  | empty => rw [prod_empty];exact squarefree_one
  | @insert p P fresh ih =>
    have pp := pr p (mem_insert_self ..)
    have rest : Primes P := fun _ h => pr _ (mem_insert_of_mem h)
    have cp : Nat.Coprime p (∏ q ∈ P, q) := Nat.coprime_prod_right_iff.mpr fun q h =>
      (Nat.coprime_primes pp (rest q h)).mpr (fun e => fresh (e.symm ▸ h))
    rw [prod_insert fresh,Nat.squarefree_mul cp]
    exact ⟨pp.prime.squarefree,ih rest⟩

theorem squarefree (pr : Primes P) (h : l ∈ rules P up D) : Squarefree l.prod := by
  rw [product h]
  exact squarefreeProduct (primes pr h)

theorem positive (pr : Primes P) (h : l ∈ rules P up D) : 0 < l.prod :=
  Nat.pos_of_ne_zero (squarefree pr h).ne_zero

private theorem budget (pr : ∀ p ∈ l, Nat.Prime p) (ord : l.Pairwise (· > ·))
    (pos : 0 < D) (low : up = false → ∀ p ∈ l, 2*lg p ≤ D) (tests : legal up D l) :
    (l.prod:ℝ) < exp D := by
  induction l generalizing up D with
  | nil => simpa only [List.prod_nil,Nat.cast_one] using (one_lt_exp_iff.mpr pos)
  | cons p l ih =>
    obtain ⟨pp,rest⟩ := List.forall_mem_cons.mp pr
    obtain ⟨sm,o⟩ := List.pairwise_cons.mp ord
    rw [legal] at tests
    have pl := lgPositive pp
    have next : 0 < D-lg p := by
      rcases tests.1 with eq|paid
      · linarith only [pl,low eq p List.mem_cons_self]
      linarith only [pl,paid]
    have bound : (!up) = false → ∀ q ∈ l, 2*lg q ≤ D-lg p := by
      intro off q hq
      have pay := tests.1.resolve_left (by intro eq;subst up;contradiction)
      linarith only [pay,lgOrder (rest _ hq) (sm _ hq)]
    have t := ih rest o next bound tests.2
    have pp' := Nat.cast_pos (α := ℝ) |>.mpr pp.pos
    rw [List.prod_cons,Nat.cast_mul,show D = lg p + (D-lg p) by ring,exp_add,lg,exp_log pp']
    exact mul_lt_mul_of_pos_left t pp'

theorem strict (pr : Primes P) (pos : 0 < D)
    (low : up = false → ∀ p ∈ P, 2*lg p ≤ D) (h : l ∈ rules P up D) :
    (l.prod:ℝ) < exp D := by
  obtain ⟨sub,ord,tests⟩ := ruleSpec.mp h
  exact budget (fun _ hp => pr _ (sub _ hp)) ord pos
    (fun off _ hp => low off _ (sub _ hp)) tests

theorem level (pr : Primes P) (pos : 0 < D)
    (low : up = false → ∀ p ∈ P, 2*lg p ≤ D) (h : l ∈ rules P up D) :
    (l.prod:ℝ) ≤ exp D := (strict pr pos low h).le

#print axioms subset
#print axioms unique
#print axioms product
#print axioms primes
#print axioms factors
#print axioms injective
#print axioms modulusInjective
#print axioms squarefreeProduct
#print axioms squarefree
#print axioms positive
#print axioms strict
#print axioms level
end Gap287.G41.Word
