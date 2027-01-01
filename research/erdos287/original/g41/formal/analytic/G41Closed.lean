import G41GroupBoth

noncomputable section G41DetectReturn

/-! Discharge the original signed tails and apply them to the strong
pair, the unit-sum problem and the exact H2 candidate class. -/
namespace Gap287.G41.Closed
open Receipt
set_option maxHeartbeats 3200000

variable {M : ℕ} (big : cut ≤ M)
include big

theorem boxes : Boxes.required M :=
  HB.Blend.boxes big (Slot.Grouping.both big)

theorem centered : Center.need M :=
  Boxes.centered big (boxes big)

theorem tails : Short.Remaining M :=
  Boxes.original big (boxes big)

theorem target : Arithmetic.Target M :=
  Reduction.combine big (tails big)

theorem primes : Arithmetic.Located M :=
  Reduction.primes big (tails big)

theorem gap :
    (∃ z, 29970*M < 80001*z ∧ z+1 ≤ M ∧ G33.Omitted M z) ∧ G33.Safe M :=
  Reduction.gap big (tails big)

theorem block : Receipt.Block M :=
  Receipt.pair big Loaded.source Application.mertens (target big)

theorem clear : Strip29.Clear M :=
  Receipt.cleared (block big) le_rfl (Nat.mul_le_mul_right _ (by decide))

omit big in
theorem receipt : OMA.R_Erdos287_erdos_287_R1_H2_R3_H3_R2_H2_R1.H2 ↔ Below cut :=
  Boxes.receipt fun _ _ h _ => boxes h

omit big in
theorem family (a : ℕ) (h : 8191 ≤ a) :
    Arithmetic.Located (Family.maximum a) ∧ G33.Safe (Family.maximum a) ∧
      Strip29.Clear (Family.maximum a) := by
  have h₀ := (Family.current a).mpr h
  exact ⟨primes h₀,(gap h₀).2, clear h₀⟩

omit big in
theorem at8200 :
    Arithmetic.Located (Family.maximum 8200) ∧ G33.Safe (Family.maximum 8200) ∧
      Strip29.Clear (Family.maximum 8200) :=
  family 8200 (by decide)

end Gap287.G41.Closed
end G41DetectReturn
