import Erdos287.DivisorTuples

/-! Exact average over a fresh two-colouring of the primes dividing
the two chosen subproducts. -/
noncomputable section
namespace Gap287.G41.Double
open Finset
open scoped Classical
set_option maxHeartbeats 1500000

namespace Colour
variable {V A B : Finset ℕ}

def permits (A B C : Finset ℕ) := A ⊆ C ∧ Disjoint B C

theorem count (sub : A ∪ B ⊆ V) (cop : Disjoint A B) :
    (V.powerset.filter (permits A B)).card = 2^(V \ (A ∪ B)).card := by
  rw [← card_powerset]
  refine card_bij' (fun C _ => C \ A) (fun T _ => A ∪ T) ?_ ?_ ?_ ?_
  · intro C hc
    obtain ⟨c,_,d⟩ := mem_filter.mp hc
    apply mem_powerset.mpr
    intro x hx
    obtain ⟨m,n⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨(mem_powerset.mp c) m,fun h =>
      (mem_union.mp h).elim n fun b => disjoint_left.mp d b m⟩
  · intro T ht
    have a := mem_powerset.mp ht
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,?_,disjoint_left.mpr ?_⟩
    · intro x hx
      exact (mem_union.mp hx).elim (fun h => sub (mem_union.mpr (Or.inl h)))
        (fun h => (mem_sdiff.mp (a h)).1)
    · intro x hx
      exact mem_union.mpr (Or.inl hx)
    intro x b h
    exact (mem_union.mp h).elim (fun c => disjoint_left.mp cop c b)
      fun t => (mem_sdiff.mp (a t)).2 (mem_union.mpr (Or.inr b))
  · intro C hc
    have a := (mem_filter.mp hc).2.1
    ext x
    simp only [mem_union,mem_sdiff]
    exact ⟨fun h => h.elim (fun b => a b) And.left, fun h => by
      by_cases b : x ∈ A
      · exact Or.inl b
      exact Or.inr ⟨h,b⟩⟩
  intro T ht
  ext x
  simp only [mem_union,mem_sdiff]
  refine ⟨fun h => h.1.resolve_left h.2,fun h => ⟨Or.inr h,?_⟩⟩
  exact fun a => (mem_sdiff.mp ((mem_powerset.mp ht) h)).2 (mem_union.mpr (Or.inl a))

def fee (A B : Finset ℕ) : ℂ := 2^(A ∪ B).card

def applyWeight (A B C : Finset ℕ) (z : ℂ) :=
  if permits A B C then fee A B * z else 0

theorem restore (sub : A ∪ B ⊆ V) (cop : Disjoint A B) (z : ℂ) :
    (∑ C ∈ V.powerset, applyWeight A B C z) = (V.powerset.card:ℂ) * z := by
  unfold applyWeight
  rw [← sum_filter,sum_const,nsmul_eq_mul,count sub cop,fee,
    ← mul_assoc,card_powerset,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,
    ← pow_add,card_sdiff_add_card_eq_card sub]

theorem restoreBound {X : Type*} (T : Finset X) (l r : X → Finset ℕ) (V : Finset ℕ)
    (sub : ∀ t ∈ T, l t ∪ r t ⊆ V) (cop : ∀ t ∈ T, Disjoint (l t) (r t))
    (w k : X → ℂ) (b : ℝ)
    (bound : ∀ C ∈ V.powerset,
        ‖∑ t ∈ T, applyWeight (l t) (r t) C (w t) * k t‖ ≤ b) :
    ‖∑ t ∈ T, w t * k t‖ ≤ b := by
  have e : (∑ C ∈ V.powerset, ∑ t ∈ T, applyWeight (l t) (r t) C (w t)*k t) =
      (V.powerset.card:ℂ) * ∑ t ∈ T, w t*k t := by
    rw [sum_comm,mul_sum]
    apply sum_congr rfl
    intro t ht
    rw [← sum_mul,restore (sub t ht) (cop t ht),mul_assoc]
  have p : (0:ℝ) < V.powerset.card := by
    rw [card_powerset,Nat.cast_pow,Nat.cast_ofNat]
    positivity
  apply le_of_mul_le_mul_left _ p
  conv_lhs => rw [← Complex.norm_natCast,← norm_mul,← e]
  exact (norm_sum_le _ _).trans ((sum_le_sum bound).trans_eq (by
    rw [sum_const,nsmul_eq_mul]))

#print axioms restore
#print axioms restoreBound
end Colour
end Gap287.G41.Double
