import G41Polynomial

/-! The untested model uses one uniform residue per prime in the union.
Each squarefree row supplies at most one owner at a prime. The two rows
can have different owners, so their average there can be negative. -/
noncomputable section
namespace Gap287.G41.Rounding
open Finset
open scoped Classical
set_option maxHeartbeats 1000000

variable {k R p : ℕ} {V : ℝ} {m n : Fin k → ℕ} {i j : Fin k} {l : Option ℕ}

def support (m : Fin k → ℕ) := (∏ i, m i).primeFactors

def owner (m : Fin k → ℕ) (p : ℕ) : Option (Fin k) :=
  if h : ∃ i, p ∣ m i then some (Classical.choose h) else none

def avg (p : ℕ) (a b : Option (Fin k)) : ℝ :=
  match a,b with
  | none,none => 1
  | some _,none | none,some _ => 0
  | some i,some j =>
    if i = j then 1/(p:ℝ) - 1/(p:ℝ)^2 else -1/(p:ℝ)^2

def rowWeight (V : ℝ) (l : Option ℕ) (m : Fin k → ℕ) : ℝ :=
  ∏ i, if l = some i.val then (1:ℝ) else Polynomial.y k V (m i)

def model (k : ℕ) (V : ℝ) (R : ℕ) (l r : Option ℕ) : ℝ :=
  ∑ m ∈ Polynomial.rows k V R l, ∑ n ∈ Polynomial.rows k V R r,
    rowWeight V l m * rowWeight V r n *
      ∏ p ∈ support m ∪ support n, avg p (owner m p) (owner n p)

theorem rowSquarefree (hm : m ∈ Polynomial.rows k V R l) :
    Squarefree (∏ i, m i) := (mem_filter.mp hm).2.1

theorem rowCoprime (hm : m ∈ Polynomial.rows k V R l) :
    (∏ i, m i).Coprime R := (mem_filter.mp hm).2.2.1

theorem rowCut (hm : m ∈ Polynomial.rows k V R l) :
    ((∏ i, if l = some i.val then 1 else m i : ℕ) : ℝ) ≤ Real.exp (0.0125*V) :=
  (mem_filter.mp hm).2.2.2

theorem rowAt (hm : m ∈ Polynomial.rows k V R l) (i : Fin k) :
    m i ∈ if l = some i.val then Polynomial.extended V else Polynomial.ordinary V :=
  Fintype.mem_piFinset.mp (mem_filter.mp hm).1 i

theorem mem_support (sq : Squarefree (∏ i, m i)) :
    p ∈ support m ↔ p.Prime ∧ ∃ i, p ∣ m i := by
  rw [support,Nat.mem_primeFactors]
  constructor
  · rintro ⟨pp,d,_⟩
    obtain ⟨i,_,di⟩ := ((Nat.prime_iff.mp pp).dvd_finsetProd_iff m).mp d
    exact ⟨pp,i,di⟩
  rintro ⟨pp,i,d⟩
  exact ⟨pp,d.trans (dvd_prod_of_mem m (mem_univ i)),sq.ne_zero⟩

theorem squareAt (sq : Squarefree (∏ i, m i)) (i : Fin k) : Squarefree (m i) :=
  fun x h => sq x (h.trans (dvd_prod_of_mem m (mem_univ i)))

theorem ownerUnique (sq : Squarefree (∏ i, m i)) (pp : p.Prime)
    (hi : p ∣ m i) (hj : p ∣ m j) : i = j := by
  by_contra ne
  apply Nat.squarefree_iff_prime_squarefree.mp sq p pp
  rw [← mul_prod_erase univ m (mem_univ i)]
  exact mul_dvd_mul hi (hj.trans (dvd_prod_of_mem m (mem_erase.mpr ⟨Ne.symm ne,mem_univ j⟩)))

theorem owner_iff (sq : Squarefree (∏ i, m i)) (pp : p.Prime) :
    owner m p = some i ↔ p ∣ m i := by
  by_cases d : ∃ j, p ∣ m j
  · rw [owner,dif_pos d,Option.some.injEq]
    exact ⟨fun e => e ▸ Classical.choose_spec d,
      fun h => ownerUnique sq pp (Classical.choose_spec d) h⟩
  rw [owner,dif_neg d]
  exact ⟨fun e => (by cases e),fun h => (d ⟨i,h⟩).elim⟩

theorem owner_none (sq : Squarefree (∏ i, m i)) (pp : p.Prime) :
    owner m p = none ↔ p ∉ support m := by
  rw [mem_support sq,and_iff_right pp]
  unfold owner
  split <;> simp_all

theorem owner_row (hm : m ∈ Polynomial.rows k V R l) (pp : p.Prime) :
    owner m p = some i ↔ p ∣ m i := owner_iff (rowSquarefree hm) pp

theorem support_eq (sq : Squarefree (∏ i, m i)) :
    support m = univ.biUnion fun i => (m i).primeFactors := by
  ext p
  rw [mem_support sq,mem_biUnion]
  exact ⟨fun ⟨pp,i,d⟩ => ⟨i,mem_univ _,Nat.mem_primeFactors.mpr ⟨pp,d,(squareAt sq i).ne_zero⟩⟩,
    fun ⟨i,_,h⟩ => ⟨Nat.prime_of_mem_primeFactors h,i,Nat.dvd_of_mem_primeFactors h⟩⟩

theorem support_split (sq : Squarefree (∏ i, m i)) :
    (↑(univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint fun i => (m i).primeFactors := by
  intro i _ j _ ne
  exact disjoint_left.mpr fun _ a b =>
    ne (ownerUnique sq (Nat.prime_of_mem_primeFactors a)
      (Nat.dvd_of_mem_primeFactors a) (Nat.dvd_of_mem_primeFactors b))

theorem support_at (sq : Squarefree (∏ i, m i)) (i : Fin k) :
    (support m).filter (fun p => owner m p = some i) = (m i).primeFactors := by
  ext p
  rw [mem_filter,mem_support sq,Nat.mem_primeFactors]
  exact ⟨fun ⟨⟨pp,_⟩,eq⟩ => ⟨pp,(owner_iff sq pp).mp eq,(squareAt sq i).ne_zero⟩,
    fun ⟨pp,d,_⟩ => ⟨⟨pp,i,d⟩,(owner_iff sq pp).mpr d⟩⟩

theorem recover (sq : Squarefree (∏ i, m i)) (i : Fin k) :
    (∏ p ∈ support m with owner m p = some i, p) = m i := by
  rw [support_at sq]
  exact Nat.prod_primeFactors_of_squarefree (squareAt sq i)

#print axioms rowSquarefree
#print axioms rowCoprime
#print axioms rowCut
#print axioms rowAt
#print axioms mem_support
#print axioms squareAt
#print axioms ownerUnique
#print axioms owner_iff
#print axioms owner_none
#print axioms owner_row
#print axioms support_eq
#print axioms support_split
#print axioms support_at
#print axioms recover
end Gap287.G41.Rounding
