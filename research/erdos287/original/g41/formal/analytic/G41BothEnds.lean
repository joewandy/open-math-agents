import G41Joint
import G41PowerJoin

/-! Both endpoints in one kernel environment. No distribution,
window, prime or day 29 reduction hypothesis remains. -/
namespace Gap287.G41.Joint
open Receipt
open OMA.R_Erdos287_erdos_287_R1_H2_R3_H3_R2_H2_R1
set_option maxHeartbeats 3000000

theorem receipt : H2 ↔ Middle :=
  transfer Power.complete

theorem original :
    H2 ↔ Power.residue cut :=
  Power.afterUpper Closed.receipt

theorem strict {A B S} (h : bottom < B) (c : Strip29.Candidate A B S) :
    Z < B ∧ B < cut :=
  locate Power.complete h c

theorem outside {M : ℕ} (b : bottom < M) (u : M ≤ Z ∨ cut ≤ M) :
    Strip29.Clear M ∧ G33.Safe M := by
  have h : Strip29.Clear M := fun A S c =>
    u.elim (strict b c).1.not_ge (strict b c).2.not_ge
  exact ⟨h,Exact.clear_safe h⟩

theorem lists :
    (∀ M, bottom < M → G33.Safe M) ↔ (∀ M, Z < M → M < cut → G33.Safe M) :=
  exact_middle Power.complete

#print axioms receipt
#print axioms original
#print axioms strict
#print axioms outside
#print axioms lists
end Gap287.G41.Joint
