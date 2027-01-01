import G41DoubleCount
import Mathlib.Data.Fintype.EquivFin

/-! Ordinary finite-fibre ranks for original labels. The ranks do not
depend on a choice of smooth functions, frequencies or short weights. -/
noncomputable section
namespace Gap287.G41.Double
open Finset
open scoped Classical
set_option maxHeartbeats 1800000


variable {A X Y : Type*} {m : ℕ} {S : Finset A} {f : A → ℕ} {u v : A}

def Multiplicity (S : Finset A) (f : A → ℕ) (m : ℕ) :=
  ∀ n, (S.filter fun i => f i = n).card ≤ m

namespace Multiplicity

def block (S : Finset A) (f : A → ℕ) (n : ℕ) := S.filter fun x => f x = n

def index (S : Finset A) (f : A → ℕ) (n : ℕ) (x : A) :=
  if h : x ∈ block S f n then ((block S f n).equivFin ⟨x,h⟩).val else 0

def rank (S : Finset A) (f : A → ℕ) (x : A) := index S f (f x) x

theorem lt (h : Multiplicity S f m) (hu : u ∈ S) : rank S f u < m := by
  have b : u ∈ block S f (f u) := mem_filter.mpr ⟨hu,rfl⟩
  rw [rank,index,dite_eq_left b]
  exact lt_of_lt_of_le (Fin.isLt _) (h _)

theorem same (hu : u ∈ S) (hv : v ∈ S) (e : f u = f v)
    (r : rank S f u = rank S f v) : u = v := by
  have a : u ∈ block S f (f v) := mem_filter.mpr ⟨hu,e⟩
  have b : v ∈ block S f (f v) := mem_filter.mpr ⟨hv,rfl⟩
  rw [rank,rank,e,index,index,dite_eq_left a,dite_eq_left b] at r
  exact congrArg Subtype.val ((block S f (f v)).equivFin.injective (Fin.ext r))

theorem total (h : Multiplicity S f m) {U : ℝ} (up : 0 ≤ U)
    (lo : ∀ x ∈ S, 0 < f x) (hi : ∀ x ∈ S, (f x:ℝ) ≤ U) :
    (S.card:ℝ) ≤ U*m := by
  let t := Icc 1 ⌊U⌋₊ ×ˢ range m
  have e : S.card ≤ t.card := by
    apply card_le_card_of_injOn (fun x => (f x, rank S f x))
    · intro x hx
      exact mem_product.mpr ⟨mem_Icc.mpr ⟨lo _ hx,Nat.le_floor (hi _ hx)⟩,
        mem_range.mpr (h.lt hx)⟩
    intro x hx y hy a
    exact same hx hy (Prod.mk.inj a).1 (Prod.mk.inj a).2
  simp only [t,card_product,Nat.card_Icc,Nat.add_sub_cancel,card_range] at e
  exact ((Nat.cast_le (α:=ℝ)).mpr e).trans
    (by rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_right (Nat.floor_le up) (Nat.cast_nonneg _))

#print axioms same
#print axioms total
end Multiplicity

theorem compress (values : A → X) (key : A → Y) {s : Finset Y}
    (size : s.card = m) (inside : ∀ x, key x ∈ s)
    (unique : ∀ x y, values x = values y → key x = key y → x = y) :
    ∃ rank : A → Fin m, ∀ x y, values x = values y → rank x = rank y → x = y := by
  refine ⟨fun x => (s.equivFinOfCardEq size) ⟨key x,inside x⟩,?_⟩
  intro x y e z
  exact unique x y e (congrArg Subtype.val ((s.equivFinOfCardEq size).injective z))

#print axioms compress
end Gap287.G41.Double
