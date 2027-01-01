import G41ClassicalGate
import G41ClassicalActual
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! Both endpoints are covered by product tests. The remaining
exceptional-modulus predicate is constant at fixed cardinalities of
the auxiliary assignment, the two words and the marked list. -/
noncomputable section
namespace Gap287.G41.Slot
open Finset Real Large
open scoped Classical
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false

def count (f n h m l : ℕ) := f.divisors.card * (2^n * 2^h * 2^l * 2^m)
def cheap (x : ℝ) (f n h m l : ℕ) : Prop := (count f n h m l:ℝ) < cutoff (log x)

theorem prime_count {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime) :
    (∏ p ∈ P, p : ℕ).divisors.card = ∏ _ ∈ P, (2:ℕ) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P fresh ih =>
    have pp := hp p (mem_insert_self ..)
    have rest : ∀ q ∈ P, q.Prime := fun q hq => hp q (mem_insert_of_mem hq)
    have cp : p.Coprime (∏ q ∈ P, q) := Nat.coprime_prod_right_iff.mpr fun q hq =>
      (Nat.coprime_primes pp (rest _ hq)).mpr fun e => fresh (e.symm ▸ hq)
    rw [prod_insert fresh,prod_insert fresh,cp.card_divisors_mul,ih rest,pp.divisors]
    simp [pp.ne_one.symm]

theorem range_iff {Q : ℕ} {x : ℝ} (p : 0 < Q) :
    Q ∈ mainRange x ↔ edge x < Q ∧ Q ≤ ceiling x ∧ ¬ exceptional (log x) Q := by
  simp only [mainRange,near,extent,mem_filter,mem_sdiff,mem_Icc,ceiling,
    show 1 ≤ Q from p,true_and,not_le]
  tauto

variable {a : Main.Data} {v i j : ℕ} {A : Roots.Assignment}
  {t : List ℕ} {w : Term.Pair} {r : Term.Request} {m l : ℕ}

theorem measure (s : Setup.Genuine a.b v) (hi : i ∈ a.test.labels)
    (ok : Roots.Valid a v i j A) (nd : t.Nodup)
    (allow : Term.Allowed a v r t.toFinset) (hw : w ∈ Term.words a v r A) :
    let Q := CRT.modulus a.b i A (Term.primes w t.toFinset)
    Q = Setup.F a.b i * (Smooth.auxMod A * w.1.prod * w.2.prod * t.prod) ∧
    Q.divisors.card = count (Setup.F a.b i) A.card w.1.length t.length w.2.length := by
  obtain ⟨sh,hl⟩ := mem_product.mp hw
  obtain ⟨hs,dis⟩ := mem_filter.mp sh
  have terms := Term.supported allow ok hw
  have cop : (Setup.F a.b i).Coprime
      (∏ p ∈ A.image Prod.fst ∪ Term.primes w t.toFinset, p) :=
    Nat.coprime_prod_right_iff.mpr fun p hp =>
      (CRT.free s hi (terms p hp).1 (terms p hp).2.1).2.symm
  have pr := Word.supportPrimes allow.blocks (Word.projected ok) hs hl
  have prod : (∏ p ∈ t.toFinset, p) = t.prod := by
    simpa using List.prod_toFinset (fun n : ℕ => n) nd
  dsimp only
  constructor
  · rw [CRT.modulus,Term.union,← Word.modulusEq allow.blocks (Word.projected ok) hs hl dis,
      Word.modulus,prod]
    rfl
  rw [CRT.modulus,cop.card_divisors_mul,Term.union,prime_count pr,
    Word.splitProduct allow.blocks (Word.projected ok) hs hl dis]
  simp only [prod_const,card_image_of_injOn ok.inj,List.toFinset_card_of_nodup (Word.unique hs),
    List.toFinset_card_of_nodup (Word.unique hl),List.toFinset_card_of_nodup nd,count]

theorem actual_range (s : Setup.Genuine a.b v) (hi : i ∈ a.test.labels)
    (ok : Roots.Valid a v i j A) (p : Pos m l → ℕ) (x : ℝ)
    (nd : (primes p).Nodup) (allow : Term.Allowed a v r (primes p).toFinset)
    (hw : w ∈ Term.words a v r A) (aux : p .shared*p .extra = Smooth.auxMod A)
    (sh : p .short = w.1.prod) (lt : late p = w.2) :
    CRT.modulus a.b i A (Term.primes w (primes p).toFinset) ∈ mainRange x ↔
      edge x < Setup.F a.b i*whole p ∧ Setup.F a.b i*whole p ≤ ceiling x ∧
        cheap x (Setup.F a.b i) A.card w.1.length m l := by
  obtain ⟨eq,fee⟩ := measure s hi ok nd allow hw
  have mp : (primes p).length = m := by rw [primes,List.length_map,marks_length]
  have lp : w.2.length = l := by rw [← lt,late,List.length_map,longs_length]
  have fp : 0 < Setup.F a.b i :=
    Nat.mul_pos (Setup.slopeRange a.b hi).1 ((Nat.zero_le _).trans_lt s.interval.2)
  have pp : 0 < CRT.modulus a.b i A (Term.primes w (primes p).toFinset) :=
    Nat.mul_pos fp (prod_pos fun q hq => (Term.supported allow ok hw q hq).1.pos)
  rw [range_iff pp,exceptional,fee,not_le,eq,whole_eq,aux,sh,lt,mp,lp]
  rfl

#print axioms prime_count
#print axioms measure
#print axioms actual_range
end Gap287.G41.Slot
end
