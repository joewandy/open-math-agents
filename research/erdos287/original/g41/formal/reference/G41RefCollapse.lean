import G41Pairing

/-! Delete a set of primes and compare against the rectangular product.
In the absence of deletions the original long lower cut survives. -/
noncomputable section
namespace Gap287.G41.Collapse
open Finset Real Slots Univariate Pairing Gap287.G41.Polynomial
open scoped Classical
set_option maxHeartbeats 2700000

variable {a : Main.Data} {E P H : Finset ℕ} {l r : Option ℕ}
  {m n : Row a.b.k} {x : Tuple a.b.k}
def side (a : Main.Data) (b : Bool) (l : Option ℕ) (i : Fin a.b.k) :=
  if l = some i.val then (if b then tall a else long a) else allowed a.v a.R

def S (a : Main.Data) (b : Bool) (E : Finset ℕ) (l r : Option ℕ) :=
  if b then large a E l r else small a E l r

def box (a : Main.Data) (b : Bool) (E : Finset ℕ) (l r : Option ℕ) :=
  Fintype.piFinset (S a b E l r)

def Y (a : Main.Data) (l : Option ℕ) (i : Fin a.b.k) (t : ℕ) :=
  if l = some i.val then (1:ℝ) else y₀ a t

def rows (a : Main.Data) (l : Option ℕ) := Polynomial.rows a.b.k a.v a.R l

theorem each (hm : m ∈ rows a l) (i : Fin a.b.k) : m i ∈ side a false l i := by
  have h := Rounding.rowAt hm i
  have c := Nat.Coprime.coprime_dvd_left (dvd_prod_of_mem m (mem_univ i)) (Rounding.rowCoprime hm)
  unfold side
  split at h <;> rename_i g <;> simp only [g,if_true,Bool.false_eq_true,if_false] <;>
    exact mem_filter.mpr ⟨h,c⟩

theorem smallerSide {i : Fin a.b.k} {j t : ℕ} (h : t ∈ side a false l i) (dj : j ∣ t) :
    j ∈ side a true l i := by
  have e : t ∈ upper a (if l = some i.val then .long else .marked) := by
    by_cases g : l = some i.val
    · rw [if_pos g];exact subset a .long (by simpa only [side,exactSet,g,if_true,Bool.false_eq_true,if_false] using h)
    · rw [if_neg g];exact subset a .marked (by simpa only [side,exactSet,g,if_false] using h)
  have tp := (spec a e).1
  obtain ⟨d,rfl⟩ := dj
  rw [mul_comm] at tp e
  have r := divide a (Nat.pos_of_mul_pos_right tp) e
  by_cases g : l = some i.val <;> simpa [g,side,upper] using r

theorem noOverlap (a : Main.Data) {t : ℕ}
    (x : t ∈ allowed a.v a.R) (y : t ∈ long a) : False :=
  (mem_Ioc.mp (mem_filter.mp y).1).1.not_ge (mem_Icc.mp (mem_filter.mp x).1).2

variable {b : Bool}

theorem inside (hm : ∀ i, m i ∈ side a b l i) (hn : ∀ i, n i ∈ side a b r i)
    (h : ∀ i : Fin a.b.k, i.val ∉ E → m i = n i) : pack E m n ∈ box a b E l r := by
  apply Fintype.mem_piFinset.mpr
  rintro ⟨i,t⟩
  have x := hm i
  have y := hn i
  by_cases e : i.val ∈ E
  · cases t <;> cases b <;> by_cases g : l = some i.val <;> by_cases f : r = some i.val <;>
      simp [side,g,f,S,small,large,pack,label,e,upper,exactSet] at x y ⊢ <;> assumption
  · rw [← h i e] at y
    cases t <;> cases b <;> by_cases g : l = some i.val <;> by_cases f : r = some i.val <;>
      simp [side,g,f,S,small,large,pack,label,e,upper,exactSet] at x y ⊢ <;>
      first | assumption | exact (noOverlap a x y).elim | exact (noOverlap a y x).elim

theorem payment (a : Main.Data) (E : Finset ℕ) (l r : Option ℕ) (m n : Row a.b.k)
    (h : ∀ i : Fin a.b.k, i.val ∉ E → m i = n i) :
    Truncation.weight (w a E l r) (pack E m n) =
      Rounding.rowWeight a.v l m * Rounding.rowWeight a.v r n * (1/((∏ t,pack E m n t:ℕ):ℝ)) := by
  have f (i : Fin a.b.k) :
      (∏ t : Bool, num a (label E l r (i,t)) (pack E m n (i,t))) =
      Y a l i (m i) * Y a r i (n i) := by
    rw [Fintype.prod_bool]
    by_cases e : i.val ∈ E
    · by_cases g : l = some i.val <;> by_cases q : r = some i.val <;>
        simp [Y,pack,label,num,e,g,q,mul_comm]
    · rw [← h i e]
      by_cases g : l = some i.val <;> by_cases q : r = some i.val <;>
        simp [Y,pack,label,num,e,g,q,sq]
  unfold Truncation.weight w wt
  rw [prod_div_distrib,← Nat.cast_prod,← div_eq_mul_one_div,Fintype.prod_prod_type]
  simp only [f,prod_mul_distrib,Y,y₀,Rounding.rowWeight]

theorem lowerY (u : Estimates a) (h : m ∈ rows a l) (i : Fin a.b.k) (j : ℕ)
    (dj : j ∣ m i) : 0 ≤ Y a l i (m i) ∧ Y a l i (m i) ≤ Y a l i j := by
  have p : 0 < m i := Nat.pos_of_ne_zero (Rounding.squareAt (Rounding.rowSquarefree h) i).ne_zero
  have q := Nat.pos_of_dvd_of_pos dj p
  have lj := log_nonneg (show (1:ℝ) ≤ j by exact_mod_cast q)
  have cmp := log_le_log (Nat.cast_pos.mpr q)
    (show (j:ℝ) ≤ m i by exact_mod_cast Nat.le_of_dvd p dj)
  unfold Y
  split
  · exact ⟨zero_le_one,le_rfl⟩
  · exact ⟨Average.kp u.hp (lj.trans cmp),Average.km u.hp lj cmp⟩

theorem lowerWeight (u : Estimates a) (h : m ∈ rows a l) (z : Row a.b.k)
    (dz : ∀ i, z i ∣ m i) :
    0 ≤ Rounding.rowWeight a.v l m ∧ Rounding.rowWeight a.v l m ≤ Rounding.rowWeight a.v l z := by
  have e (i : Fin a.b.k) (_ : i ∈ (univ : Finset (Fin a.b.k))) := lowerY u h i _ (dz i)
  exact ⟨prod_nonneg fun i hi => (e i hi).1,
    prod_le_prod (fun i hi => (e i hi).1) (fun i hi => (e i hi).2)⟩

theorem pairPrice (h : aligned E H m n) :
    Truncation.weight (w a E l r) (pack E (piece H m) (piece H n)) =
      Rounding.rowWeight a.v l (piece H m)* Rounding.rowWeight a.v r (piece H n) *
      primePair E H m n := by
  rw [price h,payment a E l r _ _ (agrees h)]

abbrev Duo (a : Main.Data) := Row a.b.k × Row a.b.k

def area (a : Main.Data) (l r : Option ℕ) : Finset (Duo a) := rows a l ×ˢ rows a r
def pool (a : Main.Data) (l r : Option ℕ) :=
  (area a l r).biUnion (fun z => Rounding.support z.1 ∪ Rounding.support z.2)
def packet (E H : Finset ℕ) (z : Duo a) : Tuple a.b.k :=
  pack E (piece H z.1) (piece H z.2)
def term (a : Main.Data) (E H : Finset ℕ) (l r : Option ℕ) (z : Duo a) :=
  Rounding.rowWeight a.v l z.1 * Rounding.rowWeight a.v r z.2 * primePair E H z.1 z.2

variable {z : Duo a} {T : Finset ℕ}

theorem onPool (h : z ∈ area a l r) :
    Rounding.support z.1 ⊆ pool a l r ∧ Rounding.support z.2 ⊆ pool a l r :=
  ⟨fun _ hp => mem_biUnion.mpr ⟨z,h,mem_union_left _ hp⟩,
   fun _ hp => mem_biUnion.mpr ⟨z,h,mem_union_right _ hp⟩⟩

theorem primes (p : ℕ) (hp : p ∈ pool a l r) : Nat.Prime p := by
  obtain ⟨z,_,q⟩ := mem_biUnion.mp hp
  exact (mem_union.mp q).elim Nat.prime_of_mem_primeFactors Nat.prime_of_mem_primeFactors

theorem rough (u : Estimates a) (p : ℕ) (hp : p ∈ pool a l r) : Setup.Z a.b.k < p := by
  have pp := primes p hp
  obtain ⟨z,h,q⟩ := mem_biUnion.mp hp
  obtain ⟨f,g⟩ := mem_product.mp h
  by_contra! e
  have aux {l' : Option ℕ} {m : Row a.b.k} (h : m ∈ rows a l')
      (hm : p ∈ Rounding.support m) : False := by
    have v := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hm) (u.primes p pp e)
    rw [(Rounding.rowCoprime h).gcd_eq_one] at v
    exact pp.not_dvd_one v
  exact (mem_union.mp q).elim (aux f) (aux g)

theorem recover (h : z ∈ area a l r) :
    piece (pool a l r) z.1 = z.1 ∧ piece (pool a l r) z.2 = z.2 := by
  obtain ⟨x,y⟩ := onPool h
  obtain ⟨f,g⟩ := mem_product.mp h
  exact ⟨restore (Rounding.rowSquarefree f) x primes,restore (Rounding.rowSquarefree g) y primes⟩

theorem intoBox (h : z ∈ area a l r)
    (e : aligned E (pool a l r \ T) z.1 z.2) :
    packet (a := a) E (pool a l r \ T) z ∈ box a (decide (T ≠ ∅)) E l r := by
  obtain ⟨x,y⟩ := recover h
  obtain ⟨f,g⟩ := mem_product.mp h
  apply inside _ _ (agrees e)
  · intro i
    by_cases t : T = ∅
    · simpa [t,x] using each f i
    · rw [decide_eq_true t]
      apply smallerSide (each f i)
      exact (extract (sdiff_subset : pool a l r \ T ⊆ pool a l r) z.1 i).trans (by rw [x])
  · intro i
    by_cases t : T = ∅
    · simpa [t,y] using each g i
    · rw [decide_eq_true t]
      apply smallerSide (each g i)
      exact (extract (sdiff_subset : pool a l r \ T ⊆ pool a l r) z.2 i).trans (by rw [y])

theorem charge (u : Estimates a) (h : z ∈ area a l r) (sub : H ⊆ pool a l r)
    (e : aligned E H z.1 z.2) :
    0 ≤ term a E H l r z ∧
    term a E H l r z ≤ Truncation.weight (w a E l r) (packet (a := a) E H z) := by
  obtain ⟨x,y⟩ := recover h
  obtain ⟨f,g⟩ := mem_product.mp h
  obtain ⟨p,q⟩ := lowerWeight u f (piece H z.1) fun i => (extract sub z.1 i).trans (by rw [x])
  obtain ⟨s,t⟩ := lowerWeight u g (piece H z.2) fun i => (extract sub z.2 i).trans (by rw [y])
  have r' : 0 ≤ primePair E H z.1 z.2 := prod_nonneg fun _ _ => Pairing.positive ..
  rw [packet,pairPrice e]
  exact ⟨mul_nonneg (mul_nonneg p s) r',mul_le_mul_of_nonneg_right
    (mul_le_mul q t s (p.trans q)) r'⟩

theorem termFull (h : z ∈ area a l r) (e : aligned E (pool a l r) z.1 z.2) :
    term a E (pool a l r) l r z =
      Truncation.weight (w a E l r) (pack E z.1 z.2) := by
  obtain ⟨x,y⟩ := recover h
  simpa only [x,y,term] using (pairPrice (a := a) (l := l) (r := r) e).symm

theorem nn (u : Estimates a) (h : z ∈ area a l r) (sub : H ⊆ pool a l r) (E : Finset ℕ) :
    0 ≤ term a E H l r z := by
  by_cases t : aligned E H z.1 z.2
  · exact (charge u h sub t).1
  · simp [term,unaligned t]

#print axioms each
#print axioms smallerSide
#print axioms noOverlap
#print axioms inside
#print axioms payment
#print axioms lowerY
#print axioms lowerWeight
#print axioms pairPrice
#print axioms onPool
#print axioms primes
#print axioms rough
#print axioms recover
#print axioms intoBox
#print axioms charge
#print axioms termFull
#print axioms nn
end Gap287.G41.Collapse
