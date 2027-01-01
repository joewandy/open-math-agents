import G41SheetPayoff
import G41ClassicalTrim
import G41ClassicalRecombine
import G41CodeSeparation
import G41HBEntry

noncomputable section G41DetectRoles

/-! Each of the four projections uses its own coordinates. Products
give magnitudes and labels retain all their coordinates. This avoids
identifying two permutations with the same product. -/
namespace Gap287.G41.Slot.Deal
open Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

variable {m l : ℕ} (D : Deal m l) (p : Pos m l → ℕ)

def once := D.left.filter fun i => !(D.role i).right
def last := Pos.short :: D.other.filter (fun i => !(D.role i).left)

theorem mem_common (i : Pos m l) :
    i ∈ D.common ↔ i ∈ slots m l ∧ D.role i = .share := by
  simp [common,Role.common]

theorem mem_once (i : Pos m l) :
    i ∈ D.once ↔ i ∈ slots m l ∧ D.role i = .once := by
  rw [once,List.mem_filter,D.mem_left]
  cases D.role i <;> simp [Role.right]

theorem mem_last (i : Pos m l) :
    i ∈ D.last ↔ i = .short ∨ i ∈ slots m l ∧ D.role i = .outside := by
  rw [last,List.mem_cons,List.mem_filter,other,List.mem_filter,Function.comp_apply]
  cases D.role i <;> simp [Role.rest,Role.common,Role.left]

theorem trim_right : D.left.filter (Role.right ∘ D.role) = D.right := by
  rw [left,List.filter_filter,right]
  congr 1
  funext i
  cases h : D.role i <;> simp [h,Role.left,Role.right]

theorem trim_left : D.other.filter (Role.left ∘ D.role) = D.left := by
  rw [other,List.filter_filter,left]
  congr 1
  funext i
  cases h : D.role i <;> simp [h,Role.left,Role.rest,Role.common]

theorem chosen : value p D.right * value p D.once = D.A₁ p := by
  have h := partition p D.left (Role.right ∘ D.role)
  rw [trim_right] at h
  exact h

theorem complement :
    D.A₁ p * value p D.last = p .short * value p D.other := by
  have h := partition p D.other (Role.left ∘ D.role)
  rw [trim_left] at h
  rw [last,value_cons,mul_left_comm]
  exact congrArg _ h

theorem core :
    value p D.common * (value p D.right * (value p D.once * value p D.last)) =
      p .short * (late p).prod * (primes p).prod := by
  rw [← mul_assoc (value p D.right),chosen,complement,mul_left_comm,D.product,mul_assoc]

theorem rest_value :
    value p D.right * (value p D.once * (value p D.last * p .extra)) = D.R p := by
  rw [← mul_assoc,← mul_assoc,chosen,complement,Deal.R,rest,value_cons,value_cons]
  ring

theorem common_value : value p D.common * p .shared = D.S p :=
  mul_comm _ _

theorem fee_core (w : Pos m l → ℕ → ℂ) :
    fee w D.common p * (fee w D.right p * (fee w D.once p * fee w D.last p)) *
      (w .shared (p .shared) * w .extra (p .extra)) = ∏ i, w i (p i) := by
  have h := fee_partition w p D.left (Role.right ∘ D.role)
  rw [trim_right] at h
  have a := fee_partition w p D.other (Role.left ∘ D.role)
  rw [trim_left] at a
  have b : fee w D.common p * fee w D.other p = fee w (slots m l) p :=
    fee_partition w p (slots m l) (Role.common ∘ D.role)
  have c : fee w D.last p = w .short (p .short) *
      fee w (D.other.filter fun i => !(Role.left ∘ D.role) i) p := by
    simp [last,fee]
  have d : fee w (all m l) p = w .shared (p .shared) *
      (w .extra (p .extra) * (w .short (p .short) * fee w (slots m l) p)) := by
    simp [all,fee]
  rw [← fee_all,d,← b,← a,← h,c]
  unfold once
  simp only [Function.comp_apply]
  ring

end Gap287.G41.Slot.Deal
end G41DetectRoles
