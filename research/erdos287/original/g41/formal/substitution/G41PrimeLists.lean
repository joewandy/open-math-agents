import G41Product
import Mathlib.Data.Nat.Prime.Basic

/-! Labelled prime lists. Repeated primes and repeated bin labels are
permitted. Only the product is tested against the real interval. -/
noncomputable section
namespace Gap287.G41.Substitution
open Finset Real Reverse
open scoped ENNReal Classical
set_option maxHeartbeats 2400000

def bin (V : ℝ) (a : ℕ) : Finset ℕ :=
  (Icc 1 ⌊exp (V*((a+1:ℝ)/68))⌋₊).filter fun p =>
    p.Prime ∧ (p:ℝ) ∈ physicalBin V a

def lists (V : ℝ) : List ℕ → Finset (List ℕ)
  | [] => {[]}
  | a::x => ((bin V a) ×ˢ (lists V x)).image fun z => z.1::z.2

def hits (V : ℝ) (x : List ℕ) (l r : ℝ) : Finset (List ℕ) :=
  (lists V x).filter fun y => (y.prod:ℝ) ∈ Set.Ioc l r

/-- Discrepancy over one physical bin cut by a product interval.
The error is priced at the upper endpoint of the cutting interval. -/
def OnePrime (V ε : ℝ) : Prop :=
  ∀ a : ℕ, 4 ≤ a → a ≤ 64 → ∀ l r : ℝ, 0 < l → l < r →
    (((bin V a).filter fun p : ℕ => (p:ℝ) ∈ Set.Ioc l r).card : ℝ≥0∞) ≤
      productMass V [a] l r + ENNReal.ofReal (ε*r)

variable {V : ℝ} {a p : ℕ} {x y : List ℕ}

theorem memBin (vp : 0 < V) :
    p ∈ bin V a ↔ p.Prime ∧ (p:ℝ) ∈ physicalBin V a := by
  rw [bin,mem_filter]
  refine ⟨And.right,fun h => ⟨mem_Icc.mpr ⟨h.1.pos,Nat.le_floor ?_⟩,h⟩⟩
  have b := h.2
  rw [physicalInterval vp] at b
  exact b.2.le

theorem memLists :
    (p::y) ∈ lists V (a::x) ↔ p ∈ bin V a ∧ y ∈ lists V x := by
  rw [lists]
  constructor
  · intro h
    obtain ⟨⟨q,z⟩,b,e⟩ := mem_image.mp h
    obtain ⟨rfl,rfl⟩ := List.cons.inj e
    exact mem_product.mp b
  rintro h
  exact mem_image.mpr ⟨(p,y),mem_product.mpr h,rfl⟩

theorem prodPositive (vp : 0 < V) (hy : y ∈ lists V x) : 0 < y.prod := by
  induction x generalizing y with
  | nil =>
    rw [lists,mem_singleton] at hy
    simp [hy]
  | cons a x ih =>
    rw [lists] at hy
    obtain ⟨⟨p,z⟩,b,rfl⟩ := mem_image.mp hy
    obtain ⟨hp,hz⟩ := mem_product.mp b
    change 0 < (p::z).prod
    rw [List.prod_cons]
    exact Nat.mul_pos ((memBin vp).mp hp).1.pos (ih hz)

#print axioms memBin
#print axioms memLists
#print axioms prodPositive
end Gap287.G41.Substitution
