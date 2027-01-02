import G41PolyFactor
import G41RoundCRT
import G41Actual

/-! Apply the residue estimate to one pair of actual squarefree rows.
All prime support restrictions follow from coprimality with the extended wheel. -/
noncomputable section
namespace Gap287.G41.Rounding
open Finset Setup Length Gap287.G41.Polynomial
open scoped Classical
set_option maxHeartbeats 1800000

variable {b : Forms} {v M p : ℕ} {u : ℝ} {l r : Option ℕ} {m n : Fin b.k → ℕ}

set_option exponentiation.threshold 1024 in
theorem freePrime (s : Genuine b v) (hm : m ∈ rows b.k u (b.W.lcm v) l)
    (hp : p ∈ support m) : p.Prime ∧ p.Coprime b.W ∧ ¬p ∣ b.D ∧ 2^1000 ≤ p := by
  have pp := Nat.prime_of_mem_primeFactors hp
  have d := Nat.dvd_of_mem_primeFactors hp
  have absent : ¬ p ∣ b.W.lcm v := by
    intro bad
    apply pp.not_dvd_one
    rw [← (rowCoprime hm).gcd_eq_one]
    exact Nat.dvd_gcd d bad
  have free : ¬p ∣ b.W := fun h => absent (h.trans (Nat.dvd_lcm_left ..))
  have large : Z b.k < p := by
    by_contra! low
    have real : (p:ℝ) ≤ Setup.bound b.k :=
      (Nat.cast_le.mpr low).trans (Nat.floor_le (by unfold Setup.bound;positivity))
    exact absent ((s.primes pp).2.mpr (Or.inl real))
  refine ⟨pp,pp.coprime_iff_not_dvd.mpr free,fun d => free (s.fixed pp d).1,?_⟩
  have kp := b.kLower
  exact (Nat.pow_le_pow_left kp 1000).trans ((Nat.pow_le_pow_right ((by decide : 0 < 2).trans_le kp)
    ((by decide : 1000 ≤ 902*2).trans (Nat.mul_le_mul_left 902 kp))).trans ((belowZ b.size).trans large.le))

theorem allRoots (s : Genuine b v) (pr : p.Prime) (free : ¬p ∣ b.D) :
    ∃ f : Fin b.k → ℕ, Function.Injective f ∧ (∀ i, f i < p) ∧
      ∀ i : Fin b.k, ∀ x, p ∣ b.T i.val x ↔ x % p = f i := by
  obtain ⟨hk,div,_⟩ := sizeFacts b.size
  rw [s.modulus] at free
  obtain ⟨g,inj,ok⟩ := roots hk div s.shifts s.initial pr free
  refine ⟨fun i => g i.val,?_,fun i => (ok _ i.isLt).1,?_⟩
  · exact fun i j eq => Fin.ext (inj (mem_range.mpr i.isLt) (mem_range.mpr j.isLt) eq)
  intro i x
  rw [s.forms,(ok _ i.isLt).2,Nat.ModEq,Nat.mod_eq_of_lt (ok _ i.isLt).1]

theorem bothFree (s : Genuine b v) (hm : m ∈ rows b.k u (b.W.lcm v) l)
    (hn : n ∈ rows b.k u (b.W.lcm v) r) (hp : p ∈ support m ∪ support n) :
    p.Prime ∧ p.Coprime b.W ∧ ¬p ∣ b.D ∧ 2^1000 ≤ p := by
  rcases mem_union.mp hp with a|a
  · exact freePrime s hm a
  exact freePrime s hn a

theorem rowError (s : Genuine b v) (mp : 0 < M)
    (hm : m ∈ rows b.k u (b.W.lcm v) l) (hn : n ∈ rows b.k u (b.W.lcm v) r) :
    |(∑ x ∈ b.sample M, term b.T m x * term b.T n x) -
      Length.mass b M * (∏ p ∈ support m ∪ support n, avg p (owner m p) (owner n p))| ≤
      (2:ℝ)^(support m ∪ support n).card := by
  let P := support m ∪ support n
  have good := fun p (hp : p ∈ P) => bothFree s hm hn hp
  have pm := rowSquarefree hm
  have pn := rowSquarefree hn
  choose! f inj small exactRoot using fun p (hp : p ∈ P) =>
    allRoots s (good p hp).1 (good p hp).2.2.1
  let g := fun p x => value (f p) p (owner m p) x * value (f p) p (owner n p) x
  have xp := endpoint b mp
  have spec : Interval (b.sample M) b.W b.r (2.997*X b M) (2.999*X b M) :=
    fun _ => progression b
  have estimate := crtError (P := P) (fun _ h => (good _ h).1)
    (fun _ h => (good _ h).2.1) s.interval.2 (by positivity)
    (by linarith only [xp]) spec g
  have localSum : (∏ p ∈ P, (∑ x ∈ range p, g p x)/(p:ℝ)) =
      ∏ p ∈ P, avg p (owner m p) (owner n p) := prod_congr rfl fun p h =>
    mean (good p h).1 (inj p h) (small p h) _ _
  have unit : (2.999*X b M - 2.997*X b M)/b.W = Length.mass b M := by
    unfold Length.mass
    ring
  have actualSum : (∑ x ∈ b.sample M, ∏ p ∈ P, g p (x%p)) =
      ∑ x ∈ b.sample M, term b.T m x * term b.T n x := by
    apply sum_congr rfl
    intro x _
    rw [combine _ _ pm pn]
    apply prod_congr rfl
    intro p hp
    rw [pairTerm,actualValue (exactRoot p hp),actualValue (exactRoot p hp)]
  rw [localSum,unit,actualSum] at estimate
  apply estimate.trans
  rw [← prod_const]
  apply prod_le_prod (fun _ _ => sum_nonneg (fun _ _ => abs_nonneg _))
  intro p hp
  exact pairMass (good p hp).1 (small p hp) (coverage pm pn hp)

#print axioms freePrime
#print axioms allRoots
#print axioms bothFree
#print axioms rowError
end Gap287.G41.Rounding
