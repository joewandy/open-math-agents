import G42Greatest
import G41PowerFinish

/-! The original H2 predicates with only the two strict endpoints
changed. See ../h2/Source.md for the pinned declaration excerpts.
The candidate set need not contain A or B and need not have mass one. -/
namespace Gap287.G41.Joint
open Finset Receipt LocalGap287
open OMA.R_Erdos287_erdos_287_R1_H2_R3_H3_R2_H2_R1
set_option maxHeartbeats 3300000

def Middle : Prop :=
  ∀ A B : ℕ, 2 ≤ A → A ≤ B →
    (27182818283 * 10762645280393^509 / 5000000000) < B →
    B < (2 : ℕ) ^ (2 ^ (10000 * 4083 * (11 * 2^4079)^2) : ℕ) →
    (Icc 2 B).lcm id ≤ (∑ n ∈ Icc A B, (Icc 2 B).lcm id / n) →
    ¬ ∃ S : Finset ℕ, S ⊆ Icc A B ∧
      (∀ j : ℕ, A ≤ j → j+1 ≤ B → j ∈ S ∨ j+1 ∈ S) ∧
      (∀ y ∈ S, ∀ p : ℕ, Nat.Prime p → p ∣ y →
        p ≤ ∑ j ∈ Icc 1 (B/p), (Icc 1 (B/p)).lcm id / j) ∧
      (∀ p ∈ (Icc 2 B).filter Nat.Prime,
        p ≤ (∑ j ∈ Icc 1 (B/p), (Icc 1 (B/p)).lcm id / j) →
        p ∣ ∑ n ∈ S, (Icc 2 B).lcm id / n)

theorem same : Middle ↔ Power.residue cut := Iff.rfl

theorem upper {B : ℕ} (h : cut ≤ B) : Strip29.Clear B :=
  Closed.clear h

theorem transfer (w : Window bottom Z) : H2 ↔ Middle :=
  ((Power.combine w Closed.receipt).trans (Power.residue_iff _).symm).trans same.symm

/-- Any failure of H2 has a witness with exactly the same A, B and S
in the open interval. The upper cutoff is unnecessary here. -/
theorem locate (w : Window bottom Z) {A B S} (h : bottom < B)
    (c : Strip29.Candidate A B S) : Z < B ∧ B < cut :=
  ⟨lt_of_not_ge fun low => Power.segment w h low A S c,
   lt_of_not_ge fun high => upper high A S c⟩

theorem exact_middle (w : Window bottom Z) :
    (∀ M, bottom < M → G33.Safe M) ↔ (∀ M, Z < M → M < cut → G33.Safe M) := by
  constructor
  · exact fun h M m _ => h M ((lowerOrder.1.trans lowerOrder.2.1).trans m)
  intro h M b
  by_contra bad
  obtain ⟨A,S,c⟩ := Exact.exists_cover bad
  obtain ⟨l,u⟩ := locate w b c.candidate
  exact bad (h M l u)

theorem assigned :
    Z < Family.maximum 434 ∧ Family.maximum 434 < cut ∧
    cut ≤ Family.maximum 8200 ∧ 2*Family.maximum 8200 < Strip29.Display.lastBound Strip29.Display.H :=
  ⟨beforeCut.1,beforeCut.2,day8200⟩

#print axioms same
#print axioms upper
#print axioms transfer
#print axioms locate
#print axioms exact_middle
#print axioms assigned
end Gap287.G41.Joint
