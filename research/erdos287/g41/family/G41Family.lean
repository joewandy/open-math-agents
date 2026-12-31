import G33Count
import Mathlib.Data.Finset.Sort

/-! Nonvacuity without an analytic premise, and exact comparison of the two
cutoffs on a family of predetermined maxima. The analytic gap implication
itself is an input to the last result. -/
namespace Gap287.G41.Family
open Finset

def packet : Finset ℕ := {2,5,6,10,30}

theorem unitPacket : mass packet = 1 := by norm_num [mass,packet]

/-- Split the last term, leaving every earlier denominator unchanged. -/
theorem grow {N : ℕ} {A : Finset ℕ}
    (inside : A ⊆ Icc 2 N) (first : 2 ∈ A) (last : N ∈ A) (unit : mass A = 1)
    (big : 2 < N) :
    ∃ B : Finset ℕ, B ⊆ Icc 2 (N*30) ∧ 2 ∈ B ∧ N*30 ∈ B ∧ mass B = 1 := by
  let F := packet.image (fun n => n*N)
  have hN : 0 < N := by omega
  have fresh : F ⊆ Ioc N (N*30) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    have b := (show packet ⊆ Icc 2 30 by decide) hi
    obtain ⟨lo,up⟩ := mem_Icc.mp b
    have g := Nat.mul_lt_mul_of_pos_right (by omega : 1 < i) hN
    have h := Nat.mul_le_mul_right N up
    exact mem_Ioc.mpr (by omega)
  have sep : Disjoint (A.erase N) F := by
    apply disjoint_left.mpr
    intro i hi h
    have cap := (mem_Icc.mp (inside (mem_of_mem_erase hi))).2
    exact (mem_Ioc.mp (fresh h)).1.not_ge cap
  have inj : Set.InjOn (fun n : ℕ => n*N) ↑packet := by
    intro i _ j _ he
    exact Nat.eq_of_mul_eq_mul_right hN he
  have price : mass F = 1 / (N:ℝ) := by
    calc
      mass F = mass packet / (N:ℝ) := by
        unfold mass F
        rw [sum_image inj, div_eq_mul_inv (∑ x ∈ packet, 1 / (x:ℝ)), sum_mul]
        refine sum_congr rfl fun i _ => ?_
        rw [Nat.cast_mul,← div_eq_mul_inv,div_mul_eq_div_div]
      _ = _ := by rw [unitPacket]
  refine ⟨A.erase N ∪ F, ?_, mem_union_left _ (mem_erase.mpr ⟨by omega,first⟩),
    mem_union_right _ (mem_image.mpr ⟨30, by decide, Nat.mul_comm ..⟩), ?_⟩
  · intro i hi
    rcases mem_union.mp hi with e | e
    · have := mem_Icc.mp (inside (mem_of_mem_erase e))
      exact mem_Icc.mpr (by omega)
    · have := mem_Ioc.mp (fresh e)
      exact mem_Icc.mpr (by omega)
  · unfold mass
    rw [sum_union sep,show ∑ x ∈ F, 1 / (x:ℝ) = 1 / (N:ℝ) from price,
      sum_erase_add _ _ last]
    exact unit

theorem exactSet (r : ℕ) :
    ∃ A : Finset ℕ, A ⊆ Icc 2 (42*30^r) ∧ 2 ∈ A ∧ 42*30^r ∈ A ∧ mass A = 1 := by
  induction r with
  | zero =>
    refine ⟨{2,3,7,42}, by decide, by decide, by decide, ?_⟩
    norm_num [mass]
  | succ r ih =>
    obtain ⟨A,b,f,e,m⟩ := ih
    have : 0 < 30^r := pow_pos (by decide) _
    rw [pow_succ,← Nat.mul_assoc]
    exact grow b f e m (by omega)

theorem ordered (r : ℕ) :
    ∃ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ), StrictMono s ∧
      1 < s ⟨0,by omega⟩ ∧ (∑ i, 1 / (s i : ℝ)) = 1 ∧ s ⟨k-1,by omega⟩ = 42*30^r := by
  obtain ⟨A,inside,first,last,unit⟩ := exactSet r
  let e := A.orderEmbOfFin rfl
  have pow : 0 < 30^r := pow_pos (by decide) _
  have hk : 2 ≤ A.card := one_lt_card.mpr ⟨_,first,_,last,by omega⟩
  have bd (i : Fin A.card) : 2 ≤ e i ∧ e i ≤ 42*30^r :=
    mem_Icc.mp (inside (A.orderEmbOfFin_mem rfl i))
  have image : univ.image e = A := A.image_orderEmbOfFin_univ rfl
  refine ⟨A.card,hk,e,e.strictMono,(bd _).1,?_,?_⟩
  · have sum : mass (univ.image e) = 1 := by rw [image,unit]
    rwa [mass,sum_image e.injective.injOn] at sum
  · apply le_antisymm (bd _).2
    rw [← image] at last
    obtain ⟨i,_,hi⟩ := mem_image.mp last
    exact hi.ge.trans (e.monotone (Fin.le_def.mpr (by dsimp; omega)))

def maximum (a : ℕ) := 42*30^(2^(2^a : ℕ) : ℕ)
def threshold (R : ℕ) := (2:ℕ)^(2^R : ℕ)
def exponent (j r : ℕ) := 10000*j*(11*2^r)^2

theorem baseBound (r : ℕ) (hr : 2 ≤ r) : 2^r ≤ 42*30^r ∧ 42*30^r < 2^(8*r) := by
  constructor
  · have := Nat.pow_le_pow_left (show 2 ≤ 30 by decide) r
    omega
  · have h := Nat.pow_le_pow_right (by decide : 0 < 8) hr
    have h1 : 42 < 8^r := (by decide : 42 < 8^2).trans_le h
    rw [pow_mul, show (2:ℕ)^8 = 8*32 by decide, mul_pow]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1 (pow_pos (by decide) r))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))

/-- Compare symbolically before evaluating either tower. -/
theorem crosses (R b a : ℕ) (small : 2^b+3 ≤ R) (large : R ≤ 2^(b+1)) :
    threshold R ≤ maximum a ↔ b+1 ≤ a := by
  have step {x y : ℕ} (h : x ≤ y) : 2^x ≤ 2^y :=
    Nat.pow_le_pow_right (by decide) h
  have hr : 2 ≤ 2^(2^a : ℕ) := by
    exact (show 2 ≤ 2^1 from le_rfl).trans (step (show 1 ≤ 2^a from Nat.succ_le_of_lt (pow_pos (by decide) _)))
  obtain ⟨lo,hi⟩ := baseBound _ hr
  unfold threshold maximum
  constructor
  · intro ok
    by_contra! bad
    have bound := (Nat.add_le_add_right (step (show a ≤ b by omega)) 3).trans small
    have hb := step bound
    rw [pow_add, mul_comm] at hb
    exact (step hb).not_gt (ok.trans_lt hi)
  · intro h
    exact (step (step (large.trans (step h)))).trans lo

theorem current (a : ℕ) :
    threshold (exponent 4083 4079) ≤ maximum a ↔ 8191 ≤ a :=
  crosses _ 8190 a (by decide +kernel) (by decide +kernel)

theorem prior (a : ℕ) :
    threshold (exponent 5669 5665) ≤ maximum a ↔ 11363 ≤ a :=
  crosses _ 11362 a (by decide +kernel) (by decide +kernel)

theorem newlyCovered (a : ℕ) :
    (threshold (exponent 4083 4079) ≤ maximum a ∧
      maximum a < threshold (exponent 5669 5665)) ↔ 8191 ≤ a ∧ a ≤ 11362 := by
  rw [current, ←not_le, prior]
  omega

theorem size : (Icc 8191 11362 : Finset ℕ).card = 3172 := by
  rw [Nat.card_Icc]

theorem useThreshold (proof : ∀ M, threshold (exponent 4083 4079) ≤ M → G33.Safe M)
    {a : ℕ} (ha : 8191 ≤ a) : G33.Safe (maximum a) :=
  proof _ ((current _).mpr ha)

#print axioms unitPacket
#print axioms grow
#print axioms exactSet
#print axioms ordered
#print axioms baseBound
#print axioms crosses
#print axioms current
#print axioms prior
#print axioms newlyCovered
#print axioms size
#print axioms useThreshold
end Gap287.G41.Family
