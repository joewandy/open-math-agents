import G41WordSupport
import G41WordBlock

/-! A disjoint auxiliary projection, short and long words, and an
optional set of marked primes produce one squarefree modulus. -/
noncomputable section
namespace Gap287.G41.Word
open Finset Rosser
open scoped Classical
set_option maxHeartbeats 2100000

structure Blocks (S L J : Finset ℕ) : Prop where
  short : Primes S
  long : Primes L
  marks : Primes J
  large : ∀ p ∈ S, 2 < p
  ranges : Disjoint S L
  fresh : Disjoint (S ∪ L) J

def support (Q : Finset ℕ) (s l : List ℕ) (J : Finset ℕ) :=
  Q ∪ s.toFinset ∪ l.toFinset ∪ J

def modulus (Q : Finset ℕ) (s l : List ℕ) (J : Finset ℕ) :=
  (∏ p ∈ Q, p) * s.prod * l.prod * (∏ p ∈ J, p)

def sign (s l : List ℕ) : ℝ := (-1:ℝ)^(s.length+l.length)

variable {P S L J Q : Finset ℕ} {s l : List ℕ} {u v : Bool} {D E : ℝ}

theorem totientPrior (pr : Primes P) :
    (∏ p ∈ P, Odds.prior p) = 1 / ((∏ p ∈ P, p).totient:ℝ) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P fresh ih =>
    have pp := pr p (mem_insert_self ..)
    have rest : Primes P := fun _ h => pr _ (mem_insert_of_mem h)
    have cp : Nat.Coprime p (∏ q ∈ P, q) := Nat.coprime_prod_right_iff.mpr fun q h =>
      (Nat.coprime_primes pp (rest q h)).mpr (fun e => fresh (e.symm ▸ h))
    rw [prod_insert fresh,prod_insert fresh,Nat.totient_mul cp,Nat.totient_prime pp,
      Nat.cast_mul,Nat.cast_sub pp.pos,Nat.cast_one,ih rest,Odds.prior,div_mul_div_comm,one_mul]

theorem listPrior (h : l ∈ rules P u D) :
    word Odds.prior l = (-1:ℝ)^l.length * ∏ p ∈ l.toFinset, Odds.prior p := by
  rw [word,List.prod_toFinset _ (unique h)]

variable (b : Blocks S L J) (sub : Q ⊆ S)
variable (hs : s ∈ rules S u D) (hl : l ∈ rules L v E)
include b sub hs hl

theorem supportPrimes : Primes (support Q s l J) := by
  have q : Q ∪ s.toFinset ⊆ S := union_subset sub (subset hs)
  intro p h
  rcases mem_union.mp h with a|a
  · rcases mem_union.mp a with c|c
    · exact b.short _ (q c)
    exact b.long _ (subset hl c)
  exact b.marks _ a

theorem splitProduct {M : Type*} [CommMonoid M] (dis : Disjoint Q s.toFinset) (f : ℕ → M) :
    (∏ p ∈ support Q s l J, f p) =
      (∏ p ∈ Q, f p) * (∏ p ∈ s.toFinset, f p) * (∏ p ∈ l.toFinset, f p) *
        (∏ p ∈ J, f p) := by
  have q : Q ∪ s.toFinset ⊆ S := union_subset sub (subset hs)
  have r : Disjoint (Q ∪ s.toFinset) l.toFinset := b.ranges.mono q (subset hl)
  have m : Disjoint (Q ∪ s.toFinset ∪ l.toFinset) J :=
    b.fresh.mono_left (union_subset_union q (subset hl))
  rw [support,prod_union m,prod_union r,prod_union dis]

theorem modulusEq (dis : Disjoint Q s.toFinset) :
    modulus Q s l J = ∏ p ∈ support Q s l J, p := by
  rw [modulus,product hs,product hl,splitProduct b sub hs hl dis]

theorem modulusSquarefree (dis : Disjoint Q s.toFinset) : Squarefree (modulus Q s l J) := by
  rw [modulusEq b sub hs hl dis]
  exact squarefreeProduct (supportPrimes b sub hs hl)

theorem modulusFactors (dis : Disjoint Q s.toFinset) :
    (modulus Q s l J).primeFactors = support Q s l J := by
  rw [modulusEq b sub hs hl dis,Nat.primeFactors_prod (supportPrimes b sub hs hl)]

theorem totient (dis : Disjoint Q s.toFinset) :
    (∏ p ∈ Q, Odds.prior p) * word Odds.prior s * word Odds.prior l *
      (∏ p ∈ J, Odds.prior p) = sign s l / ((modulus Q s l J).totient:ℝ) := by
  rw [modulusEq b sub hs hl dis,div_eq_mul_one_div,
    ← totientPrior (supportPrimes b sub hs hl),splitProduct b sub hs hl dis,
    listPrior hs,listPrior hl,sign,pow_add]
  ring

#print axioms totientPrior
#print axioms listPrior
#print axioms supportPrimes
#print axioms splitProduct
#print axioms modulusEq
#print axioms modulusSquarefree
#print axioms modulusFactors
#print axioms totient
end Gap287.G41.Word
