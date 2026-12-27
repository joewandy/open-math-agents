import OuterNumerator

/-!
Expose the chosen residue on a row while all other rows disappear.
Taking the union of the chosen subsets produces any requested residue
modulo the product of the row primes.
-/

noncomputable section
namespace Gap287.G23.Outer

open Finset Real 
open scoped Classical

variable {A : Finset ℕ} {k r : ℕ} {d : Cell → ℕ} {C V : Finset Cell}
    (g : Rows A k d C)

theorem product_mod {i j : ℕ} (prime : ∀ r ∈ A, r.Prime)
    (same : ∀ r ∈ A, (i:ZMod r) = (j:ZMod r)) : i ≡ j [MOD Q A] := by
  rw [Nat.modEq_iff_dvd,Int.natCast_dvd]
  exact prod_primes_dvd _ (fun r hr => (prime r hr).prime) fun r hr =>
    Int.natCast_dvd.mp ((ZMod.natCast_eq_natCast_iff i j r).mp (same r hr)).dvd

theorem row_sum {W : ℕ → Finset Cell} (hr : r ∈ A)
    (fix : ∀ i ∈ A, ∀ e ∈ W i, e.1 = i) :
    (total A k d (A.biUnion W):ZMod r) = (total A k d (W r):ZMod r) := by
  have disj : (A : Set ℕ).PairwiseDisjoint W := by
    intro i hi j hj ne
    exact disjoint_left.mpr fun e ei ej => ne ((fix i hi _ ei).symm.trans (fix j hj _ ej))
  rw [total,sum_biUnion disj,Nat.cast_sum]
  apply sum_eq_single_of_mem r hr
  intro i hi ne
  rw [Nat.cast_sum]
  exact sum_eq_zero fun e he => other hr ((fix _ hi e he).trans_ne ne)

include g

theorem Rows.on_row (hr : r ∈ A) (y : ℕ) :
    ∃ V ⊆ C, (∀ e ∈ V, e.1 = r) ∧ (total A k d V:ZMod r) = y := by
  let : Fact r.Prime := ⟨(g.prime _ hr).1⟩
  obtain ⟨V,sub,fix,eq⟩ := g.full r hr (y / ((Q (A.erase r)*k.factorial:ℕ):ZMod r))
  refine ⟨V,sub,fix,?_⟩
  rw [total,Nat.cast_sum]
  calc
    _ = ((Q (A.erase r)*k.factorial:ℕ):ZMod r) * ∑ e ∈ V, (d e:ZMod r)⁻¹ := by
      rw [mul_sum]
      exact sum_congr rfl fun e he => g.same hr (sub he) (fix e he)
    _ = _ := by rw [eq,mul_div_cancel₀ _ (g.unit hr)]

theorem Rows.lift (y : ℕ) : ∃ V ⊆ C, total A k d V ≡ y [MOD Q A] := by
  choose! W sub fix eq using fun i (hi : i ∈ A) => g.on_row hi y
  refine ⟨A.biUnion W,?_,product_mod (fun i hi => (g.prime i hi).1) ?_⟩
  · intro e he
    obtain ⟨i,hi,hw⟩ := mem_biUnion.mp he
    exact sub i hi hw
  · intro i hi
    exact (row_sum hi fix).trans (eq i hi)

#print axioms product_mod
#print axioms row_sum
#print axioms Rows.on_row
#print axioms Rows.lift
end Gap287.G23.Outer
end
