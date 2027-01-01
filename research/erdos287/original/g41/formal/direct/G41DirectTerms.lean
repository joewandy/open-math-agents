import G41Draws
import G41LogAtoms
import G41PartnerReady
import G41DirectPrice

/-! A signed direct cell at an actual progression. The level depends
on the full prime tuple. In particular no short upper sieve is used
in place of a long lower bound. -/
noncomputable section
namespace Gap287.G41.DirectTerms
open Real Finset Cells Draws LogSwap
open scoped Classical
set_option maxHeartbeats 2700000

variable {x y t : List ℕ} {s : Finset ℕ} {i j p n : ℕ} {V : ℝ}

theorem available (unique : t.Nodup) (inside : ∀ p ∈ t, p ∈ s) :
    t ∈ draw V (t.map (Test.bin V)) s := by
  induction t generalizing s with
  | nil => simp [draw]
  | cons p t ih =>
    have h := List.nodup_cons.mp unique
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨inside _ (.head _),rfl⟩,
      mem_image.mpr ⟨t,ih h.2 (fun q hq => mem_erase.mpr
        ⟨fun e => h.1 (e ▸ hq),inside _ (.tail _ hq)⟩),rfl⟩⟩

theorem scale (vp : 0 < V) (p : ℕ) :
    (fine V p:ℝ) ≤ point V p ∧ point V p < (fine V p:ℝ)+1 := by
  obtain ⟨_,_,l,u⟩ := smallGrid vp p
  rw [LogSwap.point, mul_div_assoc]
  constructor <;> linarith only [l,u]

theorem inLists (vp : 0 < V) (h : ∀ p ∈ t, p.Prime) :
    t ∈ lists V (t.map (fine V)) := by
  induction t with
  | nil => simp [lists]
  | cons p t ih =>
    exact memLists.mpr ⟨(memAtom vp).mpr ⟨h _ (.head _),scale vp p⟩,
      ih fun q hq => h q (.tail _ hq)⟩

theorem slots (vp : 0 < V) (mem : t ∈ lists V y) (grid : y ∈ Price.pieces x) :
    t.map (Test.bin V) = x ∧ t.map (fine V) = y ∧ Price.Inside (logs V t) y := by
  rw [← Price.gridPieces] at grid
  induction x generalizing t y with
  | nil =>
    simp only [Price.grid,List.mem_singleton] at grid
    subst y
    simp only [lists,mem_singleton] at mem
    subst t
    exact ⟨rfl,rfl,.nil⟩
  | cons a x ih =>
    obtain ⟨j,hj,hy⟩ := List.mem_flatMap.mp grid
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    rw [lists] at mem
    obtain ⟨⟨p,u⟩,m,rfl⟩ := mem_image.mp mem
    obtain ⟨hp,hu⟩ := mem_product.mp m
    have aa := (memAtom vp).mp hp
    have k : fine V p = 20*a+j := (Nat.floor_eq_iff (by
      exact le_trans (Nat.cast_nonneg _) aa.2.1 : 0 ≤ point V p)).mpr aa.2
    obtain ⟨l,g,lo,hi⟩ := smallGrid vp p
    have eq : Test.bin V p = a := by have := List.mem_range.mp hj; omega
    obtain ⟨b,c,d⟩ := ih hu hz
    refine ⟨by simp [eq,b],by simp [k,c],.cons ?_ d⟩
    exact k ▸ (show (fine V p:ℝ)/1360 ≤ log (p:ℝ)/V ∧
      log (p:ℝ)/V ≤ ((fine V p:ℝ)+1)/1360 from ⟨lo,hi.le⟩)

def present (n : ℕ) (t : List ℕ) := t.Nodup ∧ ∀ q ∈ t, q ∈ n.primeFactors

theorem identity (vp : 0 < V) (n : ℕ) (grid : y ∈ Price.pieces x) :
    marks V n x y = (lists V y).filter (present n) := by
  ext t
  constructor
  · intro h
    obtain ⟨m,e⟩ := mem_filter.mp h
    obtain ⟨a,b,_⟩ := distinct m
    rw [← e]
    exact mem_filter.mpr ⟨inLists vp (fun p h => Nat.prime_of_mem_primeFactors (b _ h)),a,b⟩
  · intro h
    obtain ⟨m,a,b⟩ := mem_filter.mp h
    obtain ⟨c,d,_⟩ := slots vp m grid
    exact mem_filter.mpr ⟨c ▸ (available (V:=V) a b),d⟩

def level (V : ℝ) (a : Row) (y t : List ℕ) :=
  tick (Price.actual a y) - (logs V t).sum

theorem certified {a : Row} (vp : 0 < V) (ha : a ∈ signedRows)
    (grid : y ∈ Price.pieces a.bins) (h : t ∈ lists V y) :
    Ready (logs V t) (tick (Price.actual a y)) ∧
    1 ≤ 17*level V a y t ∧ 17*level V a y t ≤ 10 := by
  obtain ⟨_,_,_,f⟩ := Price.validated ha grid
  have r := f _ (slots vp h grid).2.2
  exact ⟨r,r.range⟩

theorem argument (V : ℝ) (a : Row) (y t : List ℕ) :
    Price.charge Price.canonical (Price.plus a) (Price.actual a y)
      (0 + (t.map (LogSwap.point V)).sum) =
      Price.canonical.f (Price.plus a) (17*level V a y t) := by
  have scaled : (t.map (LogSwap.point V)).sum = 1360 * (logs V t).sum := by
    induction t with
    | nil => simp [logs]
    | cons p t ih =>
      rw [List.map_cons,List.sum_cons,ih,show logs V (p::t) = log (p:ℝ)/V :: logs V t by rfl,
        List.sum_cons,LogSwap.point]
      ring
  rw [Price.normalized,zero_add,scaled,level,tick]
  congr 1
  ring

def divides (T : ℕ → ℕ) (t : List ℕ) (n : ℕ) : ℝ :=
  if present (T n) t then 1 else 0

def price (a : Main.Data) (i j : ℕ) :=
  Test.base a.test a.v (a.unmarked {i,j}) i

def sieve (a : Main.Data) (v i j : ℕ) (row : Row) (y : List ℕ) : ℝ :=
  ∑ t ∈ lists a.v y,
    ∑ n ∈ a.test.nodes, price a i j n * divides (a.b.T j) t n *
      Rosser.directWeight (Setup.Z a.b.k) v a.v (level a.v row y t) (Draws.sign row) true
        (Rosser.hit (a.b.T j n))

def reserve (a : Main.Data) (v i j : ℕ) (row : Row) (y : List ℕ) : ℝ :=
  ∑ t ∈ lists a.v y,
    ∑ n ∈ a.test.nodes, price a i j n * divides (a.b.T j) t n *
      Rosser.charge (Draws.sign row) v (a.b.T j n)

theorem noneReserved (a : Main.Data) (i j : ℕ) (row : Row) (y : List ℕ) :
    reserve a 1 i j row y = 0 := by
  simp [reserve,Rosser.charge,Rosser.reserve,Nat.not_prime_one]

theorem expanded {a : Main.Data} (i j : ℕ) (vp : 0 < a.v)
    {row : Row} (hy : y ∈ Price.pieces row.bins) :
    weighted a.test a.v (a.unmarked {i,j}) i j row y =
      ∑ t ∈ lists a.v y, ∑ n ∈ a.test.nodes, price a i j n * divides (a.b.T j) t n *
        (Draws.sign row * Test.rough a.v (a.b.T j n)) := by
  rw [weighted,sum_comm (s := lists a.v y)]
  apply sum_congr rfl
  intro n _
  have m : ∑ t ∈ lists a.v y, divides (a.b.T j) t n =
      ((marks a.v (a.b.T j n) row.bins y).card:ℝ) := by
    rw [identity vp _ hy,← sum_boole]
    rfl
  rw [← sum_mul,← mul_sum,m]
  change price a i j n * Draws.charged a.v (a.b.T j n) row y = _
  unfold Draws.charged
  ring

theorem bound {a : Main.Data} {v : ℕ} (s : Setup.Genuine a.b v)
    (big : Family.threshold (Family.exponent 4083 4079) ≤ a.M)
    (hj : j ∈ a.test.labels) (i : ℕ) {row : Row} (hy : y ∈ Price.pieces row.bins) :
    weighted a.test a.v (a.unmarked {i,j}) i j row y ≤
      sieve a v i j row y + reserve a v i j row y := by
  rw [expanded i j (Length.logPower a.b big) hy,sieve,reserve,← sum_add_distrib]
  exact sum_le_sum fun t _ =>
    Rosser.actualDirect a s big hj i (a.unmarked {i,j})
      (level a.v row y t) (Draws.sign row) true (divides (a.b.T j) t)
      (fun _ _ => by unfold divides;split <;> norm_num)

#print axioms available
#print axioms scale
#print axioms inLists
#print axioms slots
#print axioms identity
#print axioms certified
#print axioms argument
#print axioms noneReserved
#print axioms expanded
#print axioms bound
end Gap287.G41.DirectTerms
