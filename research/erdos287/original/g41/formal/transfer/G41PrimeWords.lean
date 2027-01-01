import G41TermScale

/-! Discrepancy with the von Mangoldt weight. The upper and lower
coordinates are evaluated on the same labelled lists of distinct marks.
The absolute value in the estimate is taken after summing the marks. -/
noncomputable section
namespace Gap287.G41.Term
open Finset Real Rosser LogSwap DirectTerms
open scoped Classical ArithmeticFunction
set_option maxHeartbeats 3500000

variable {b : Forms} {M v i j : ℕ} {a : Main.Data}
variable {t y : List ℕ} {r : Cells.Row}
variable {F : Finset Roots.Assignment} {c : Roots.Assignment → ℝ}

def drawCost (a : Main.Data) (v i j : ℕ) (r : Cells.Row) (y t : List ℕ) :=
  ∑ n ∈ a.test.nodes, price a i j n * divides (a.b.T j) t n *
    Rosser.directWeight (Setup.Z a.b.k) v a.v (level a.v r y t) (Draws.sign r) true
      (hit (a.b.T j n))

theorem draws (a : Main.Data) (v i j : ℕ) (r : Cells.Row) (y : List ℕ) :
    sieve a v i j r y =
    ∑ t ∈ (lists a.v y).filter List.Nodup, drawCost a v i j r y t := by
  rw [sieve,sum_filter]
  apply sum_congr rfl
  intro t _
  split
  · rfl
  next d => simp [divides,present,d]

theorem markEq (big : Family.threshold (Family.exponent 4083 4079) ≤ a.M)
    (hj : j ∈ a.test.labels) (pr : Primes t.toFinset) (un : t.Nodup)
    {n : ℕ} (hn : n ∈ a.test.nodes) :
    divides (a.b.T j) t n = marks a j t.toFinset n := by
  have vp := Length.logPower a.b big
  have ne : a.b.T j n ≠ 0 := by
    intro e
    have h := (Length.forms a.b big hj hn).1
    rw [e,Nat.cast_zero,Real.log_zero] at h
    exact vp.not_ge h
  have eq : present (a.b.T j n) t ↔ ∀ p ∈ t.toFinset, p ∣ a.b.T j n := by
    rw [present,and_iff_right un]
    exact ⟨fun h p hp => Nat.dvd_of_mem_primeFactors (h p (List.mem_toFinset.mp hp)),
      fun h p hp => Nat.mem_primeFactors.mpr
        ⟨pr p (List.mem_toFinset.mpr hp),h p
          (List.mem_toFinset.mpr hp),ne⟩⟩
  simp only [divides,eq,marks,boole]
  split <;> rfl

theorem draw (big : Family.threshold (Family.exponent 4083 4079) ≤ a.M)
    (hj : j ∈ a.test.labels) (pr : Primes t.toFinset) (un : t.Nodup)
    (v i : ℕ) (r : Cells.Row) (y : List ℕ) :
    drawCost a v i j r y t = a.test.w / a.v *
      mix (Price.plus r) (level a.v r y t) (evaluatedAt a v i j t.toFinset (fun n => Λ n)) := by
  let input (n : ℕ) := onInput (Setup.Z a.b.k) v a.v (hit (a.b.T j n))
  let f (n : ℕ) (q : Request) :=
    Λ (a.b.T i n) * ((a.unmarked {i,j} n)^2 * marks a j t.toFinset n * input n q)
  change drawCost a v i j r y t = a.test.w / a.v *
      mix (Price.plus r) (level a.v r y t) (fun q => ∑ n ∈ a.test.nodes, f n q)
  rw [drawCost,mixSum _ _ _ f,mul_sum]
  apply sum_congr rfl
  intro n hn
  rw [markEq big hj pr un hn,Term.directWeight]
  have b (q : Request) : f n q =
      (Λ (a.b.T i n) * ((a.unmarked {i,j} n)^2 * marks a j t.toFinset n)) * input n q :=
    (mul_assoc ..).symm
  rw [funext b,mixScalar]
  unfold price Test.base
  change a.test.w * (a.unmarked {i,j} n)^2 * (Λ (a.b.T i n) / a.v) *
    marks a j t.toFinset n * mix (Price.plus r) (level a.v r y t) (input n) = _
  ring

theorem product {P : List ℕ} (nodup : P.Nodup) (pr : Primes P.toFinset) :
    (∏ p ∈ P.toFinset, Odds.prior p) = 1/(Nat.totient P.prod:ℝ) := by
  have e := List.prod_toFinset (fun p => p) nodup
  have k : P.prod = ∏ p ∈ P.toFinset, p := by simpa using e.symm
  rw [Word.totientPrior pr,k]

def atPrime (a : Main.Data) (v i j : ℕ) (F : Finset Roots.Assignment)
    (c : Roots.Assignment → ℝ) (r : Cells.Row) (y : List ℕ) (x : ℝ) (t : List ℕ) :=
  mix (Price.plus r) (level a.v r y t)
    (residual a v i j F c t.toFinset (fun n => Λ n) id x)

def prime (a : Main.Data) (v i j : ℕ) (F : Finset Roots.Assignment)
    (c : Roots.Assignment → ℝ) (r : Cells.Row) (y : List ℕ) (x : ℝ) :=
  ∑ t ∈ (lists a.v y).filter List.Nodup, atPrime a v i j F c r y x t

theorem drawIdentity (s : Setup.Genuine b v)
    (big : Family.threshold (Family.exponent 4083 4079) ≤ M)
    (hi : i ∈ range b.k) (hj : j ∈ range b.k)
    (e : Roots.Expansion (Progression.data M s) v i j F c)
    (sv : ReservedSmall (Progression.data M s) v)
    (hr : r ∈ Cells.signedRows) (hy : y ∈ Price.pieces r.bins)
    (ht : t ∈ lists (Length.V b M) y) (un : t.Nodup) :
    let a := Progression.data M s
    drawCost a v i j r y t -
      1/(t.prod.totient:ℝ) * Partner.direct a v i j (Price.plus r) (level a.v r y t) =
    a.test.w/a.v * (atPrime a v i j F c r y (ReverseMain.right a i) t -
      atPrime a v i j F c r y (ReverseMain.left a i) t) := by
  intro a
  let d := level a.v r y t
  let p := Price.plus r
  let f (q : Request) := residual a v i j F c t.toFinset (fun n => Λ n) id
    (ReverseMain.right a i) q - residual a v i j F c t.toFinset (fun n => Λ n) id
    (ReverseMain.left a i) q
  let z := evaluatedAt a v i j t.toFinset (fun n => Λ n)
  have h (q : Request) (l : q.z ≤ directEnd) :
      z q - f q = width a i id * main a v i j q * (∏ u ∈ t.toFinset, Odds.prior u) := by
    unfold z f
    rw [atEndpoints s big hi hj (allowed big sv hr hy ht l) e,sub_sub_cancel]
  have m := requestDiff (d:=d) p z f _ _ h
  have pr := (allowed big sv hr hy ht (q:=up directEnd d) le_rfl).blocks.marks
  have k : a.test.w/a.v * width a i id = scale a := primeScale s big hi
  rw [draw big hj pr un,atPrime,atPrime,mixture]
  change a.test.w/a.v * mix p d z - _ * Partner.direct a v i j p d =
    a.test.w/a.v * mix p d f
  rw [← priced,← k,← product un pr]
  linear_combination (a.test.w/a.v) * m

theorem directIdentity (s : Setup.Genuine b v)
    (big : Family.threshold (Family.exponent 4083 4079) ≤ M)
    (hi : i ∈ range b.k) (hj : j ∈ range b.k)
    (e : Roots.Expansion (Progression.data M s) v i j F c)
    (sv : ReservedSmall (Progression.data M s) v)
    (hr : r ∈ Cells.signedRows) (hy : y ∈ Price.pieces r.bins) :
    let a := Progression.data M s
    sieve a v i j r y - DirectMain.model a v i j r y =
      a.test.w/a.v * (prime a v i j F c r y (ReverseMain.right a i) -
        prime a v i j F c r y (ReverseMain.left a i)) := by
  intro a
  rw [draws,DirectMain.model,← sum_sub_distrib,prime,prime,← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro t ht
  exact drawIdentity s big hi hj e sv hr hy (mem_filter.mp ht).1 (mem_filter.mp ht).2

def allowance (a : Main.Data) (x : ℝ) :=
  10^16 * Error.exterior a.b.k a.v * Error.loss x

theorem lossBound {u l : ℝ} (s : Setup.Genuine b v)
    (big : Family.threshold (Family.exponent 4083 4079) ≤ M)
    (hi : i ∈ range b.k)
    (lo : |l| ≤ allowance (Progression.data M s) (Setup.x b M i 2.997))
    (up : |u| ≤ allowance (Progression.data M s) (Setup.x b M i 2.999)) :
    let a := Progression.data M s
    |a.test.w*(u-l)| ≤ 1/10^20*a.d^2 ∧ |a.test.w/a.v*(u-l)| ≤ 1/10^20*a.d^2 := by
  intro a
  have p := a.test.wp
  have vp : 1 ≤ a.v := (PrimeMass.base b big).vp
  have m : a.test.w * |u-l| ≤ 1/10^20*a.d^2 := by
    apply le_trans _ (Error.pairExpanded s big hi)
    apply mul_le_mul_of_nonneg_left _ p
    have h := (abs_sub u l).trans (add_le_add up lo)
    exact h.trans (by unfold allowance;apply le_of_eq;rw [add_comm,← mul_add];rfl)
  rw [abs_mul,abs_mul,abs_of_nonneg p,abs_of_nonneg (div_nonneg p (zero_le_one.trans vp))]
  exact ⟨m,le_trans (mul_le_mul_of_nonneg_right (div_le_self p vp) (abs_nonneg _)) m⟩

def PrimeBound (a : Main.Data) (v i j : ℕ) (F : Finset Roots.Assignment)
    (c : Roots.Assignment → ℝ) :=
  ∀ r ∈ Cells.signedRows, ∀ y ∈ Price.pieces r.bins, ∀ t : ℝ, t = 2.997 ∨ t = 2.999 →
    |prime a v i j F c r y (Setup.x a.b a.M i t)| ≤ allowance a (Setup.x a.b a.M i t)

theorem primeReturn (s : Setup.Genuine b v)
    (big : Family.threshold (Family.exponent 4083 4079) ≤ M)
    (hi : i ∈ range b.k) (hj : j ∈ range b.k)
    (e : Roots.Expansion (Progression.data M s) v i j F c)
    (sv : ReservedSmall (Progression.data M s) v)
    (h : PrimeBound (Progression.data M s) v i j F c) :
    DirectMain.Discrepancy (Progression.data M s) v i j := by
  intro r hr y hy
  rw [directIdentity s big hi hj e sv hr hy]
  exact (lossBound s big hi (h r hr y hy _ (Or.inl rfl)) (h r hr y hy _ (Or.inr rfl))).2

#print axioms draws
#print axioms markEq
#print axioms draw
#print axioms product
#print axioms drawIdentity
#print axioms directIdentity
#print axioms lossBound
#print axioms primeReturn
end Gap287.G41.Term
