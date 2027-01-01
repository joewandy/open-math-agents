import G41StartGrid
import G27Local
import G40Starts

/-! The actual G40 retained-row optimization, uniformly in the extra ordinary rows.
Every power row and every compulsory short ordinary row is present. -/
namespace Gap287.G41.Grid
open Finset G40.Starts
open scoped Classical

set_option maxHeartbeats 2000000

/-- The first power of p strictly above the integer grid cutoff. -/
noncomputable def base (M p : ℕ) := p^(Nat.log p (h M) + 1)

/-- E may select any of the other ordinary rows. -/
noncomputable def primes (M : ℕ) (E : Finset ℕ) :=
  (Icc 2 M).filter fun p => p.Prime ∧ base M p ≤ M ∧
    (p ≤ h M ∨ M/p < K M ∨ p ∈ E)

noncomputable def retained (M : ℕ) (E : Finset ℕ) :=
  (Icc (start M) M).filter fun n => ∃ p ∈ primes M E, base M p ∣ n

noncomputable def slice (M : ℕ) (Y : Finset ℕ) (p : ℕ) :=
  Y.filter fun n => base M p ∣ n

/-- A single global mask with exactly the row-by-row integrality tests. -/
noncomputable def masks (M : ℕ) (E : Finset ℕ) :=
  (retained M E).powerset.filter fun Y =>
    ∀ p ∈ primes M E, G40.grid (P M) (slice M Y p)

variable {M p q r n : ℕ} {E Y X : Finset ℕ}

theorem firstPower (hp : p.Prime) : h M < base M p :=
  Nat.lt_pow_succ_log_self hp.one_lt _

theorem ordinary (hp : p.Prime) (above : h M < p) : base M p = p := by
  have z : Nat.log p (h M) = 0 := by
    by_cases low : h M = 0
    · simp [low]
    have t : Nat.log p (h M) < 1 :=
      (Nat.log_lt_iff_lt_pow hp.one_lt low).mpr (by simpa)
    omega
  rw [base, z, zero_add, pow_one]

theorem required (E : Finset ℕ) (hp : p.Prime) (above : h M < p) (short : M/p < K M)
    (startPos : 0 < start M) (interval : n ∈ Icc (start M) M) (dvd : p ∣ n) :
    n ∈ retained M E := by
  obtain ⟨lo,hi⟩ := mem_Icc.mp interval
  have cap := (Nat.le_of_dvd (startPos.trans_le lo) dvd).trans hi
  refine mem_filter.mpr ⟨interval,p,mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,cap⟩,
    hp,?_,Or.inr (Or.inl short)⟩,?_⟩ <;> rwa [ordinary hp above]

theorem outside (mp : 0 < M) (d : n ∣ P M) : n ∉ retained M E := by
  intro inside
  obtain ⟨p,hp,pn⟩ := (mem_filter.mp inside).2
  have prime := (mem_filter.mp hp).2.1
  exact noLarge mp prime (firstPower prime) (pn.trans d)

theorem onePrime (mp : 0 < M) (hp : p.Prime) (hq : q.Prime)
    (pn : base M p ∣ n) (qn : base M q ∣ n) (pos : 0 < n) (cap : n ≤ M) :
    p = q := by
  by_contra ne
  have both := (Nat.coprime_pow_primes _ _ hp hq ne).mul_dvd_of_dvd_of_dvd pn qn
  have lower := Nat.mul_le_mul (firstPower (M := M) hp) (firstPower (M := M) hq)
  exact (square mp).not_ge (by
    rw [sq]
    exact lower.trans ((Nat.le_of_dvd pos both).trans cap))

theorem maskGrid (startPos : 0 < start M) (member : Y ∈ masks M E) :
    G40.grid (P M) Y := by
  obtain ⟨subset,ok⟩ := mem_filter.mp member
  have all := mem_powerset.mp subset
  have eq : (primes M E).biUnion (slice M Y) = Y := by
    ext n
    constructor
    · intro hn
      obtain ⟨p,_,a⟩ := mem_biUnion.mp hn
      exact (mem_filter.mp a).1
    · intro hn
      obtain ⟨p,hp,hd⟩ := (mem_filter.mp (all hn)).2
      exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hn,hd⟩⟩
  have disjoint : (↑(primes M E) : Set ℕ).PairwiseDisjoint (slice M Y) := by
    intro p hp q hq ne
    apply disjoint_left.mpr
    intro n hn hm
    obtain ⟨ny,d⟩ := mem_filter.mp hn
    obtain ⟨lo,hi⟩ := mem_Icc.mp (mem_filter.mp (all ny)).1
    exact ne (onePrime ((startPos.trans_le lo).trans_le hi)
      (mem_filter.mp hp).2.1 (mem_filter.mp hq).2.1 d (mem_filter.mp hm).2
      (startPos.trans_le lo) hi)
  have rows : G40.mass Y = ∑ p ∈ primes M E, G40.mass (slice M Y p) := by
    conv_lhs => rw [← eq]
    exact sum_biUnion disjoint
  unfold G40.grid at ok
  choose! z hz using ok
  refine ⟨∑ p ∈ primes M E, z p,?_⟩
  rw [rows,mul_sum,Nat.cast_sum]
  exact sum_congr rfl hz

/-- Connect G40's real-valued grid predicate to the reduced rational denominator. -/
theorem exactGrid : G40.grid (P M) Y ↔ (G27.rs Y).den ∣ P M := by
  have cast : (G27.rs Y:ℝ) = G40.mass Y := by
    simp only [G27.rs,G40.mass,Rat.cast_sum,Rat.cast_div,Rat.cast_one,Rat.cast_natCast]
  constructor
  · rintro ⟨z,hz⟩
    have v : G27.rs Y = (z:ℚ) / (P M:ℚ) := by
      apply Rat.cast_injective (α := ℝ)
      rw [cast, Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,
        eq_div_iff (by exact_mod_cast Nat.lcmUpto_ne_zero (h M)),mul_comm]
      exact hz
    have hd := Rat.den_dvd (z:ℤ) (P M)
    rw [Rat.divInt_eq_div, Int.cast_natCast, Int.cast_natCast, Int.natCast_dvd_natCast] at hd
    rwa [v]
  · intro d
    obtain ⟨t,ht⟩ := d
    have nz : 0 ≤ (G27.rs Y).num :=
      Rat.num_nonneg.mpr ((Rat.cast_nonneg (K := ℝ)).mp (cast.symm ▸ G40.nonnegative Y))
    refine ⟨t * (G27.rs Y).num.toNat, ?_⟩
    rw [ht,← cast, Nat.cast_mul, Nat.cast_mul]
    have h : (G27.rs Y:ℝ) * (G27.rs Y).den = ((G27.rs Y).num:ℝ) := by
      exact_mod_cast Rat.mul_den_eq_num (G27.rs Y)
    have num : (((G27.rs Y).num.toNat:ℕ):ℝ) = ((G27.rs Y).num:ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg nz
    rw [num,← h]
    ring

theorem localGrid (hp : p.Prime) (pos : 0 < start M) (sub : X ⊆ Icc (start M) M)
    (global : G40.grid (P M) X) : G40.grid (P M) (slice M X p) := by
  apply exactGrid.mpr
  let F := slice M X p
  change (G27.rs F).den ∣ Nat.lcmUpto (h M)
  rw [← Nat.factorization_le_iff_dvd (G27.rs F).den_ne_zero (Nat.lcmUpto_ne_zero _),
    Finsupp.le_def]
  intro q
  by_contra! bad
  let j := (G27.rs F).den.factorization q
  have hj : 0 < j := (Nat.zero_le _).trans_lt bad
  have hq : q.Prime := Nat.prime_of_mem_primeFactors
    (show q ∈ (G27.rs F).den.factorization.support from Finsupp.mem_support_iff.mpr hj.ne')
  rw [Nat.factorization_lcmUpto _ hq] at bad
  have full : base M q ∣ (G27.rs F).den :=
    (pow_dvd_pow _ bad).trans (Nat.ordProj_dvd _ _)
  obtain ⟨n,hn,qd⟩ := G27.denHit hq (Nat.succ_pos _) full
  obtain ⟨inX,pd⟩ := mem_filter.mp hn
  obtain ⟨lo,hi⟩ := mem_Icc.mp (sub inX)
  have mp := (pos.trans_le lo).trans_le hi
  have eq := onePrime mp hq hp qd pd (pos.trans_le lo) hi
  subst q
  have clear : ¬base M p ∣ (G27.rs X).den :=
    fun h' => noLarge mp hp (firstPower hp) (h'.trans (exactGrid.mp global))
  exact (G27.powerRowLocal hp X).mp clear full

theorem projection (pos : 0 < start M) (sub : X ⊆ Icc (start M) M)
    (global : G40.grid (P M) X) (E : Finset ℕ) : X ∩ retained M E ∈ masks M E := by
  refine mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,?_⟩
  intro p hp
  have eq : slice M (X ∩ retained M E) p = slice M X p := by
    ext n
    simp only [slice,mem_filter,mem_inter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h =>
      ⟨⟨h.1,mem_filter.mpr ⟨sub h.1,p,hp,h.2⟩⟩,h.2⟩⟩
  rw [eq]
  exact localGrid (mem_filter.mp hp).2.1 pos sub global

/-- The minimum is taken on the full reference interval with no edge constraints
on the catalogue itself. The trial filter in G40 then imposes the edge conditions. -/
noncomputable def problem (hr : 3 ≤ r) (E : Finset ℕ) :
    Problem (start (42*30^r)) (42*30^r) where
  H := retained (42*30^r) E
  masks := masks (42*30^r) E
  ordered := by have := position hr; omega
  bounded := filter_subset ..
  leftOff := outside (by positivity) (reference hr)
  rightOff := outside (by positivity) (endpoint hr)
  legal := fun _ h => mem_powerset.mp (mem_filter.mp h).1
  empty := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),fun _ _ => ⟨0,?_⟩⟩
    simp [G40.mass,slice]

theorem restricts (hr : 3 ≤ r) (E : Finset ℕ) :
    Restricts (problem hr E) (P (42*30^r)) :=
  fun _ sub global => projection (lt_of_lt_of_le (by decide) (position hr).1) sub global E

#print axioms firstPower
#print axioms ordinary
#print axioms required
#print axioms outside
#print axioms onePrime
#print axioms maskGrid
#print axioms exactGrid
#print axioms localGrid
#print axioms projection
#print axioms restricts
end Gap287.G41.Grid
