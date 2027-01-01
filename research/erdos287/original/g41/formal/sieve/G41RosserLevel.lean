import G41RosserTree
import G41Knots

/-! Exact cutoff form of the L5 recurrence. Every endpoint is open, so a
cubic prefix at equality pays its immediate failure contribution. -/
noncomputable section
namespace Gap287.G41.Rosser
open Finset Real Price
set_option maxHeartbeats 1600000

def miss (P : Finset ℕ) (g : ℕ → ℝ) (z : ℝ) := survival (through P z) g
def err (P : Finset ℕ) (g : ℕ → ℝ) (up : Bool) (D z : ℝ) :=
  deviation (through P z) up D g

def radius (up : Bool) (s : ℝ) := if up then max 3 s else s
def param (D : ℝ) (p : ℕ) := D / lg p - 1

variable {P : Finset ℕ} {p : ℕ} {D z s t : ℝ} {up : Bool}

theorem throughSubset (P : Finset ℕ) (h : s ≤ t) : through P s ⊆ through P t :=
  fun _ hp => mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.trans_le h⟩

theorem exactBelow (pr : Primes P) (hp : p ∈ through P z) :
    below (through P z) p = through P (lg p) := by
  obtain ⟨mem,lt⟩ := mem_filter.mp hp
  ext q
  simp only [through,below,mem_filter]
  constructor
  · rintro ⟨⟨hq,_⟩,le⟩
    exact ⟨hq,lgOrder (pr _ hq) le⟩
  exact fun h => ⟨⟨h.1,h.2.trans lt⟩,(lgIff (pr _ h.1) (pr _ mem)).mp h.2⟩

theorem radiusFacts (dom : cutoff up ≤ s) :
    1 ≤ s ∧ s ≤ radius up s ∧ 1 + cutoff (!up) ≤ radius up s ∧
    (radius up s = s ∨ up = true ∧ s ≤ 3 ∧ radius up s = 3) := by
  cases up
  · change 2 ≤ s at dom
    exact ⟨by linarith,le_rfl,by change 1+(1:ℝ) ≤ s;linarith,Or.inl rfl⟩
  change 1 ≤ s at dom
  refine ⟨dom,le_max_right ..,?_,?_⟩
  · change (1:ℝ)+2 ≤ max 3 s
    norm_num
  rcases le_total 3 s with h|h
  · exact Or.inl (max_eq_right h)
  exact Or.inr ⟨rfl,h,max_eq_left h⟩

theorem radiusPos (dom : cutoff up ≤ s) : 0 < radius up s :=
  zero_lt_one.trans_le ((radiusFacts dom).1.trans (radiusFacts dom).2.1)

theorem newBounds (zp : 0 < z) (level : D = s*z) (dom : cutoff up ≤ s) :
    0 < D ∧ 0 < D/radius up s ∧ D/radius up s ≤ z := by
  have dp := level.symm ▸ mul_pos (zero_lt_one.trans_le (radiusFacts dom).1) zp
  refine ⟨dp,div_pos dp (radiusPos dom),(div_le_iff₀ (radiusPos dom)).mpr ?_⟩
  rw [level,mul_comm]
  exact mul_le_mul_of_nonneg_left (radiusFacts dom).2.1 zp.le

theorem exactFront (P : Finset ℕ) (zp : 0 < z) (level : D = s*z)
    (dom : cutoff up ≤ s) :
    front (through P z) up D = through P (D / radius up s) := by
  have b := newBounds zp level dom
  have r := radiusPos dom
  ext p
  simp only [front,through,mem_filter]
  rcases (radiusFacts dom).2.2.2 with eq|⟨rfl,lo,eq⟩
  · have id : D/radius up s = z := (div_eq_iff r.ne').mpr
      (by rw [eq,mul_comm z,level])
    rw [id]
    refine ⟨And.left,fun h => ⟨h,?_⟩⟩
    cases up
    · exact Or.inl rfl
    have t : 3 ≤ s := eq ▸ (show 3 ≤ radius true s from le_max_left ..)
    exact Or.inr (by rw [level];nlinarith only [h.2,mul_le_mul_of_nonneg_right t zp.le])
  have test : lg p < D / radius true s ↔ 3*lg p < D := by
    rw [lt_div_iff₀ r,eq,mul_comm]
  constructor
  · exact fun h => ⟨h.1.1,test.mpr (h.2.resolve_left (by decide))⟩
  exact fun h => ⟨⟨h.1,h.2.trans_le b.2.2⟩,Or.inr (test.mp h.2)⟩

theorem child (pr : Primes P) (dom : cutoff up ≤ s)
    (hp : p ∈ through P (D/radius up s)) :
    0 < lg p ∧ radius up s - 1 ≤ param D p ∧ cutoff (!up) ≤ param D p ∧
      D-lg p = param D p*lg p := by
  have lp := lgPositive (pr _ (mem_filter.mp hp).1)
  have key := (lt_div_iff₀ (radiusPos dom)).mp (mem_filter.mp hp).2
  rw [mul_comm] at key
  have z := (lt_div_iff₀ lp).mpr key
  unfold param
  refine ⟨lp,sub_le_sub_right z.le _,by linarith only [z,(radiusFacts dom).2.2.1],?_⟩
  rw [sub_mul,one_mul,div_mul_cancel₀ _ lp.ne']

theorem L5 (pr : Primes P) (zp : 0 < z) (level : D = s*z)
    (dom : cutoff up ≤ s) (g : ℕ → ℝ) :
    err P g up D z =
      miss P g (D/radius up s) - miss P g z +
        ∑ p ∈ through P (D/radius up s), g p * err P g (!up) (D-lg p) (lg p) := by
  have good : Primes (through P z) := fun p h => pr _ (mem_filter.mp h).1
  rw [err,recursion good,exactFront P zp level dom,miss,miss]
  congr 1
  apply sum_congr rfl
  intro p hp
  have sub := throughSubset P (newBounds zp level dom).2.2
  rw [exactBelow pr (sub hp)]
  rfl

theorem l5Count (pr : Primes P) (zp : 0 < z) (level : D = s*z)
    (dom : cutoff up ≤ s) (hp : p ∈ through P (D/radius up s)) :
    (through P (lg p)).card < (through P z).card := by
  have mem := throughSubset P (newBounds zp level dom).2.2 hp
  rw [← exactBelow pr mem]
  exact countBelow mem

#print axioms throughSubset
#print axioms exactBelow
#print axioms radiusFacts
#print axioms radiusPos
#print axioms newBounds
#print axioms exactFront
#print axioms child
#print axioms L5
#print axioms l5Count
end Gap287.G41.Rosser
