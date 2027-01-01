import G41WordTotient

/-! Disjointness and size on the two partner blocks. The possible extra
primes are confined to the external marked set. -/
noncomputable section
namespace Gap287.G41.Word
open Finset Rosser Real
open scoped Classical
set_option maxHeartbeats 1900000

variable {Z v i j : ℕ} {V z d : ℝ} {J : Finset ℕ} {u : Bool} {s l : List ℕ}
variable {a : Main.Data} {A : Roots.Assignment}

theorem shortBig (a : Main.Data) (v : ℕ) :
    ∀ p ∈ short (Setup.Z a.b.k) v a.v, 2 < p := by
  intro p hp
  have kp : 2 ≤ a.b.k := le_trans (by decide) a.b.kLower
  apply lt_of_le_of_lt _ (blockSpec.mp hp).2.1
  apply le_trans _ (Setup.belowZ a.b.size)
  apply le_trans kp
  simpa using Nat.pow_le_pow_right (by omega : 1 ≤ a.b.k) (show 1 ≤ 902*a.b.k by omega)

theorem separate (Z v : ℕ) (V z : ℝ) :
    Disjoint (short Z v V) (long Z v V z) := by
  apply disjoint_left.mpr
  intro p hp hq
  exact (blockSpec.mp hp).2.2.2.2.not_ge (blockSpec.mp hq).2.2.2.1

theorem actualBlocks (a : Main.Data) (v : ℕ) (z : ℝ) (pr : Primes J)
    (marks : ∀ p ∈ J, small a.v ≤ lg p ∧ z*a.v ≤ lg p) :
    Blocks (short (Setup.Z a.b.k) v a.v) (long (Setup.Z a.b.k) v a.v z) J := by
  refine ⟨blockPrimes _ _ _ _,blockPrimes _ _ _ _,pr,shortBig a v,separate ..,disjoint_left.mpr ?_⟩
  intro p hp hm
  rcases mem_union.mp hp with h|h
  · exact (blockSpec.mp h).2.2.2.2.not_ge (marks p hm).1
  exact (blockSpec.mp h).2.2.2.2.not_ge (marks p hm).2

theorem projected (h : Roots.Valid a v i j A) :
    A.image Prod.fst ⊆ short (Setup.Z a.b.k) v a.v := by
  intro p hp
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  exact (h.mem x hx).1

theorem shortSize (vp : 0 < V) (h : s ∈ rules (short Z v V) u (shortLevel V)) :
    (s.prod:ℝ) ≤ exp (shortLevel V) := by
  apply level (D := shortLevel V) (blockPrimes _ _ _ _) (mul_pos (by norm_num) vp) _ h
  intro _ p hp
  have t := (blockSpec.mp hp).2.2.2.2
  unfold shortLevel
  unfold small at t
  linarith only [t,vp]

theorem longSize (vp : 0 < V) (dp : 0 < d) (low : u = false → 2*z ≤ d)
    (h : l ∈ rules (long Z v V z) u (d*V)) :
    (l.prod:ℝ) ≤ exp (d*V) := by
  apply level (blockPrimes _ _ _ _) (mul_pos dp vp) _ h
  intro off p hp
  linarith only [(blockSpec.mp hp).2.2.2.2,mul_le_mul_of_nonneg_right (low off) vp.le]

theorem projectedSize (h : Roots.Valid a v i j A) :
    ((∏ p ∈ A.image Prod.fst, p : ℕ):ℝ) ≤ exp (0.025*a.v) := by
  rw [prod_image h.inj]
  exact h.size

theorem directSize {b : Bool} (vp : 0 < a.v) (dp : 0 < d)
    (low : u = false → 2*z ≤ d) (h : Roots.Valid a v i j A)
    (hs : s ∈ rules (short (Setup.Z a.b.k) v a.v) b (shortLevel a.v))
    (hl : l ∈ rules (long (Setup.Z a.b.k) v a.v z) u (d*a.v)) (J : Finset ℕ) :
    (modulus (A.image Prod.fst) s l J : ℝ) ≤
      exp ((0.025004+d)*a.v) * ((∏ p ∈ J, p : ℕ):ℝ) := by
  rw [modulus,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
    show (0.025004+d)*a.v = 0.025*a.v + shortLevel a.v + d*a.v by unfold shortLevel;ring,
    exp_add,exp_add]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul (projectedSize h) (shortSize vp hs)
    (by positivity) (exp_pos _).le) (longSize vp dp low hl) (by positivity)
    (by positivity)) (by positivity)

#print axioms shortBig
#print axioms separate
#print axioms actualBlocks
#print axioms projected
#print axioms shortSize
#print axioms longSize
#print axioms projectedSize
#print axioms directSize
end Gap287.G41.Word
