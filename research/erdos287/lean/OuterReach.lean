import OuterChinese
import OuterSpectrum

/-!
Each cleared numerator is determined by its residue at the target prime
and its quotient by that prime. The quotient is short enough to give a
large set of attainable residues without choosing a probability law on
row representations.
-/

noncomputable section
namespace Gap287.G23.Outer

open Finset Real 
open scoped Classical

variable {A : Finset ℕ} {k p : ℕ} {d : Cell → ℕ} {C : Finset Cell}
    (g : Rows A k d C)

theorem quotient_equal {x y : ℕ} (same : (x:ZMod p) = y) (eq : x/p = y/p) : x = y := by
  have mod := (ZMod.natCast_eq_natCast_iff' x y p).mp same
  exact (Nat.mod_add_div x p).symm.trans (by rw [mod,eq,Nat.mod_add_div])

theorem size_bound {a m w : ℕ} (pp : 0 < p) (many : p ≤ a)
    (pack : a ≤ m * (a*w/p+1)) : p ≤ m * (w+1) := by
  apply Nat.le_of_mul_le_mul_left _ (pp.trans_le many)
  calc
    a*p ≤ (m*(a*w/p+1))*p := Nat.mul_le_mul_right _ pack
    _ = m*((a*w/p)*p+p) := by ring
    _ ≤ m*(a*w+a) := Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.div_mul_le_self _ _) many)
    _ = a*(m*(w+1)) := by ring

variable [Fact p.Prime]

include g

theorem Rows.pack (unit : ∀ e ∈ C, ¬p ∣ e.1*d e) :
    Q A ≤ #(reach C (term p d)) * (Q A*(k.factorial*#C)/p+1) := by
  choose V sub mod using g.lift
  let F (i : ℕ) := ((∑ e ∈ V i, term p d e),total A k d (V i)/p)
  let q := Q A*(k.factorial*#C)/p+1
  have inc : Set.MapsTo F ↑(Finset.range (Q A)) ↑(reach C (term p d) ×ˢ Finset.range q) := by
    intro i _
    exact mem_product.mpr ⟨mem_reach.mpr ⟨V i,sub i,rfl⟩,
      mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (g.total_le (sub i))))⟩
  have inj : Set.InjOn F ↑(Finset.range (Q A)) := by
    intro i hi j hj eq
    have eq1 : (∑ e ∈ V i, term p d e) = ∑ e ∈ V j, term p d e := congrArg Prod.fst eq
    have eq2 : total A k d (V i)/p = total A k d (V j)/p := congrArg Prod.snd eq
    have rel : (total A k d (V i):ZMod p) = total A k d (V j) := by
      rw [g.reduce (sub i) unit,g.reduce (sub j) unit,eq1]
    have same := mod i
    rw [quotient_equal rel eq2] at same
    exact (same.symm.trans (mod j)).eq_of_lt_of_lt (mem_range.mp hi) (mem_range.mp hj)
  simpa only [card_range,card_product,q] using card_le_card_of_injOn F inc inj

theorem Rows.many (unit : ∀ e ∈ C, ¬p ∣ e.1*d e) (large : p ≤ Q A) :
    p ≤ #(reach C (term p d)) * (k.factorial*#C+1) :=
  size_bound (Fact.out : p.Prime).pos large (g.pack unit)

theorem Rows.wave_bound (unit : ∀ e ∈ C, ¬p ∣ e.1*d e) (large : p ≤ Q A)
    {Z : ℝ} (cap : log (k.factorial*(#C:ℝ)+1) ≤ Z) :
    (p:ℝ) ≤ exp Z * #(reach C (term p d)) := by
  have pack : (p:ℝ) ≤ #(reach C (term p d)) * (k.factorial*(#C:ℝ)+1) := by
    exact_mod_cast g.many unit large
  rw [mul_comm]
  exact pack.trans (mul_le_mul_of_nonneg_left ((log_le_iff_le_exp (by positivity)).mp cap)
    (Nat.cast_nonneg _))

#print axioms quotient_equal
#print axioms size_bound
#print axioms Rows.pack
#print axioms Rows.many
#print axioms Rows.wave_bound
end Gap287.G23.Outer
end
