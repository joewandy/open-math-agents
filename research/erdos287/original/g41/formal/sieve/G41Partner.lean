import G41RosserTree

/-! The signed two-range comparison on one input. The short level and the
direct and reversed long endpoints are the ones in the G41 proof. -/
noncomputable section
namespace Gap287.G41.Rosser
open Finset Real
open scoped Classical
set_option maxHeartbeats 1900000

def hit (y p : ℕ) : ℝ := if p ∣ y then 1 else 0

def block (Z v : ℕ) (a b : ℝ) : Finset ℕ :=
  (Icc 2 ⌊exp b⌋₊).filter fun p => p.Prime ∧ Z < p ∧ p ≠ v ∧ a ≤ lg p ∧ lg p < b

def small (V : ℝ) := 0.000000000001 * V
def shortLevel (V : ℝ) := 0.000004 * V
def directEnd : ℝ := 4/68
def reverseEnd : ℝ := 1/4
def reverseLevel : ℝ := 0.56986

def short (Z v : ℕ) (V : ℝ) := block Z v 0 (small V)
def long (Z v : ℕ) (V z : ℝ) := block Z v (small V) (z*V)

def combine (su sl lu ll : ℝ) := su*ll - (su-sl)*lu

def upperPair (Z v : ℕ) (V z d : ℝ) (g : ℕ → ℝ) :=
  weight (short Z v V) true (shortLevel V) g * weight (long Z v V z) true (d*V) g

def lowerPair (Z v : ℕ) (V z d : ℝ) (g : ℕ → ℝ) :=
  combine (weight (short Z v V) true (shortLevel V) g)
    (weight (short Z v V) false (shortLevel V) g)
    (weight (long Z v V z) true (d*V) g)
    (weight (long Z v V z) false (d*V) g)

def directWeight (Z v : ℕ) (V d a : ℝ) (keep : Bool) (g : ℕ → ℝ) :=
  if 0 ≤ a then a * upperPair Z v V (min directEnd (d/2)) d g
  else if keep = true ∧ 2*directEnd ≤ d then a * lowerPair Z v V directEnd d g
  else 0

def reverseWeight (Z v : ℕ) (V : ℝ) (g : ℕ → ℝ) :=
  upperPair Z v V reverseEnd reverseLevel g

variable {P : Finset ℕ} {p y Z v : ℕ} {V a b z d : ℝ}

theorem blockSpec : p ∈ block Z v a b ↔
    p.Prime ∧ Z < p ∧ p ≠ v ∧ a ≤ lg p ∧ lg p < b := by
  rw [block,mem_filter]
  refine ⟨And.right,fun h => ⟨mem_Icc.mpr ⟨h.1.two_le,Nat.le_floor ?_⟩,h⟩⟩
  exact ((log_lt_iff_lt_exp (Nat.cast_pos.mpr h.1.pos)).mp h.2.2.2.2).le

theorem blockPrimes (Z v : ℕ) (a b : ℝ) : Primes (block Z v a b) :=
  fun _ h => (blockSpec.mp h).1

theorem hitRange (P : Finset ℕ) (y : ℕ) : UnitWeights P (hit y) := by
  intro p _
  unfold hit
  split <;> norm_num

theorem whenFree (clear : ∀ p ∈ P, ¬p ∣ y) : survival P (hit y) = 1 := by
  apply prod_eq_one
  intro p hp
  rw [hit,if_neg (clear p hp),sub_zero]

theorem whenHit (hp : p ∈ P) (h : p ∣ y) : survival P (hit y) = 0 := by
  apply prod_eq_zero hp
  rw [hit,if_pos h,sub_self]

theorem lowerIdentity {su sl si lu ll li : ℝ}
    (sp : 0 ≤ si) (lp : 0 ≤ li) (slo : sl ≤ si) (sup : si ≤ su)
    (llo : ll ≤ li) (lup : li ≤ lu) :
    combine su sl lu ll ≤ si * li := by
  have a := mul_nonneg (sp.trans sup) (sub_nonneg.mpr llo)
  have b := mul_nonneg (sub_nonneg.mpr (slo.trans sup)) (sub_nonneg.mpr lup)
  have c := mul_nonneg (sub_nonneg.mpr slo) lp
  unfold combine
  linarith only [a,b,c]

theorem pairBounds (Z v : ℕ) (V z d : ℝ) {g : ℕ → ℝ}
    (s : UnitWeights (short Z v V) g) (l : UnitWeights (long Z v V z) g) :
    lowerPair Z v V z d g ≤ survival (short Z v V) g * survival (long Z v V z) g ∧
    survival (short Z v V) g * survival (long Z v V z) g ≤ upperPair Z v V z d g := by
  obtain ⟨sl,su⟩ := sandwich (blockPrimes Z v 0 (small V)) s (shortLevel V)
  obtain ⟨ll,lu⟩ := sandwich (blockPrimes Z v (small V) (z*V)) l (d*V)
  exact ⟨lowerIdentity (survivalNonneg s) (survivalNonneg l) sl su ll lu,
    mul_le_mul su lu (survivalNonneg l) ((survivalNonneg s).trans su)⟩

theorem upperPos (Z v : ℕ) (V z d : ℝ) (y : ℕ) :
    0 ≤ upperPair Z v V z d (hit y) :=
  (mul_nonneg (survivalNonneg (hitRange _ y)) (survivalNonneg (hitRange _ y))).trans
    (pairBounds Z v V z d (hitRange _ y) (hitRange _ y)).2

theorem clearUpper (s : ∀ p ∈ short Z v V, ¬p ∣ y)
    (l : ∀ p ∈ long Z v V z, ¬p ∣ y) (d : ℝ) :
    1 ≤ upperPair Z v V z d (hit y) := by
  have h := (pairBounds Z v V z d (hitRange _ y) (hitRange _ y)).2
  rwa [whenFree s,whenFree l,one_mul] at h

#print axioms blockSpec
#print axioms blockPrimes
#print axioms hitRange
#print axioms whenFree
#print axioms whenHit
#print axioms lowerIdentity
#print axioms pairBounds
#print axioms upperPos
#print axioms clearUpper
end Gap287.G41.Rosser
