import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.Linarith

/-! Reciprocal prime masses on the labelled twentieths. The bin is closed
on the left and open on the right, including at the cumulative threshold. -/
noncomputable section
namespace Gap287.G41.LogSwap
open Finset Real
set_option maxHeartbeats 2400000

def point (V : ℝ) (p : ℕ) : ℝ := 1360*log (p:ℝ)/V

def atom (V : ℝ) (i : ℕ) : Finset ℕ :=
  (Icc 1 ⌊exp (((i:ℝ)+1)*V/1360)⌋₊).filter fun p : ℕ =>
    p.Prime ∧ (i:ℝ) ≤ point V p ∧ point V p < (i:ℝ)+1

def Input (V ε : ℝ) : Prop :=
  ∀ i : ℕ, 80 ≤ i → i < 340 → ∀ t : ℝ, (i:ℝ) ≤ t → t ≤ (i:ℝ)+1 →
    |(∑ p ∈ (atom V i).filter (fun p => t ≤ point V p), 1/(p:ℝ)) -
      ∫ x in t..(i:ℝ)+1, 1/x| ≤ ε

def lists (V : ℝ) : List ℕ → Finset (List ℕ)
  | [] => {[]}
  | i::y => ((atom V i) ×ˢ (lists V y)).image fun z => z.1::z.2

def value (V : ℝ) (y : List ℕ) (f : ℝ → ℝ) (z : ℝ) :=
  ∑ l ∈ lists V y, (1/(l.prod:ℝ)) * f (z+(l.map (point V)).sum)

variable {V : ℝ} {i p : ℕ} {x y : List ℕ}

theorem memAtom (vp : 0 < V) :
    p ∈ atom V i ↔ p.Prime ∧ (i:ℝ) ≤ point V p ∧ point V p < (i:ℝ)+1 := by
  rw [atom,mem_filter]
  refine ⟨And.right,fun h => ⟨mem_Icc.mpr ⟨h.1.pos,Nat.le_floor ?_⟩,h⟩⟩
  have pp : 0 < (p:ℝ) := by exact_mod_cast h.1.pos
  rw [← log_le_iff_le_exp pp]
  have b := (div_lt_iff₀ vp).mp h.2.2
  linarith only [b]

theorem memLists :
    (p::x) ∈ lists V (i::y) ↔ p ∈ atom V i ∧ x ∈ lists V y := by
  rw [lists]
  constructor
  · intro h
    obtain ⟨⟨q,z⟩,b,e⟩ := mem_image.mp h
    obtain ⟨rfl,rfl⟩ := List.cons.inj e
    exact mem_product.mp b
  rintro h
  exact mem_image.mpr ⟨(p,x),mem_product.mpr h,rfl⟩

theorem valueCons (V : ℝ) (i : ℕ) (y : List ℕ) (f : ℝ → ℝ) (z : ℝ) :
    value V (i::y) f z =
      ∑ p ∈ atom V i, (1/(p:ℝ)) * value V y f (z+point V p) := by
  have inj : Function.Injective (fun z : ℕ × List ℕ => z.1::z.2) := by
    intro s t e
    exact Prod.ext (List.cons.inj e).1 (List.cons.inj e).2
  rw [value,lists,sum_image inj.injOn,sum_product]
  apply sum_congr rfl
  intro p _
  rw [value,mul_sum]
  apply sum_congr rfl
  intro l _
  simp only [List.prod_cons,Nat.cast_mul,List.map_cons,List.sum_cons,add_assoc]
  ring

#print axioms memAtom
#print axioms memLists
#print axioms valueCons
end Gap287.G41.LogSwap
