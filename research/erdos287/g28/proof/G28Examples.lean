import G28Gap
import Mathlib.Tactic.NormNum.Prime

/-! Both patterns are attained by genuine exact sums at every large
exponent. No assignment of the low bits except the all-zero vector is lost. -/
namespace Gap287.G28
open Finset G27
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option exponentiation.threshold 40000

theorem first : RowLoss 16 1181 :=
  ⟨by decide, by decide, by norm_num, by decide +kernel⟩

theorem triple : RowLoss 24 20107 :=
  ⟨by decide, by decide, by norm_num, by decide +kernel⟩

private def two : Bool → Bool → Finset ℕ
  | false,false => ∅
  | true,false => {1,3,4,5,8,14,15,16}
  | false,true => {2,3,4,5,9,10,12,16}
  | true,true => {1,2,3,4,5,6,7,8,9,12,14,16}

private def three : Bool → Bool → Bool → Finset ℕ
  | false,false,false => ∅
  | true,false,false => {1,4,5,6,7,8,10,11,13,14,16,20,21,22,23,24}
  | false,true,false => {2,4,5,6,7,8,9,11,12,14,16,17,18,20,21,23,24}
  | true,true,false => {1,2,4,5,6,7,8,10,13,14,17,18,19,20,22,23,24}
  | false,false,true => {3,4,5,6,7,8,9,10,11,12,14,15,16,17,18,20,21,23,24}
  | true,false,true => {1,3,4,5,6,7,8,10,11,13,18,19,22,23,24}
  | false,true,true => {2,3,4,5,6,7,8,9,10,11,13,14,16,18,20,21,22,23,24}
  | true,true,true => {1,2,3,4,5,6,7,8,9,12,13,17,23,24}

private theorem maskTwo (x y : Bool) (ok : x = true ∨ y = true) :
    let J := two x y
    J ⊆ Icc 1 16 ∧ 16 ∈ J ∧ (1181 ∣ ∑ j ∈ J, Nat.factorial 16/j) ∧
    (1 ∈ J ↔ x = true) ∧ (2 ∈ J ↔ y = true) := by
  revert ok
  cases x <;> cases y <;> decide +kernel

private theorem maskThree (x y z : Bool) (ok : x = true ∨ y = true ∨ z = true) :
    let J := three x y z
    J ⊆ Icc 1 24 ∧ 24 ∈ J ∧ (20107 ∣ ∑ j ∈ J, Nat.factorial 24/j) ∧
    (1 ∈ J ↔ x = true) ∧ (2 ∈ J ↔ y = true) ∧ (3 ∈ J ↔ z = true) := by
  revert ok
  cases x <;> cases y <;> cases z <;> decide +kernel

private theorem must {p e K : ℕ} {S : Finset ℕ}
    (loss : RowLoss K p) (he : 0 < e) (s : fixedUnit (K*p^e) S) :
    ∃ j ∈ Icc 1 (cutoff K), j*p^e ∈ S := by
  obtain ⟨_,last,sub,one⟩ := s
  refine forced loss he last
    (fun n hn => ⟨lt_of_lt_of_le (by decide : 0 < 2) (sub n hn).1,(sub n hn).2⟩) ?_
  unfold rs at one
  have h := congrArg (fun v : ℚ => (v:ℝ)) one
  push_cast at h
  exact h

theorem two_bits {e : ℕ} (he : 0 < e) (big : 2^17000 ≤ 16*1181^e) (x y : Bool) :
    (∃ S : Finset ℕ, fixedUnit (16*1181^e) S ∧
      (1181^e ∈ S ↔ x = true) ∧ (2*1181^e ∈ S ↔ y = true)) ↔
      x = true ∨ y = true := by
  constructor
  · rintro ⟨S,s,hx,hy⟩
    obtain ⟨j,hj,h⟩ := must first he s
    obtain ⟨lo,hi⟩ := mem_Icc.mp hj
    change j ≤ 2 at hi
    interval_cases j
    · exact Or.inl (hx.mp (by simpa using h))
    · exact Or.inr (hy.mp h)
  · intro ok
    obtain ⟨sub,last,dv,hx,hy⟩ := maskTwo x y ok
    obtain ⟨S,s,atSite⟩ := (exactMask first.prime he first.cut big sub last).mpr dv
    exact ⟨S,s,by simpa using (atSite 1).trans hx,(atSite 2).trans hy⟩

theorem three_bits {e : ℕ} (he : 0 < e) (big : 2^17000 ≤ 24*20107^e) (x y z : Bool) :
    (∃ S : Finset ℕ, fixedUnit (24*20107^e) S ∧
      (20107^e ∈ S ↔ x = true) ∧ (2*20107^e ∈ S ↔ y = true) ∧ (3*20107^e ∈ S ↔ z = true)) ↔
      x = true ∨ y = true ∨ z = true := by
  constructor
  · rintro ⟨S,s,hx,hy,hz⟩
    obtain ⟨j,hj,h⟩ := must triple he s
    obtain ⟨lo,hi⟩ := mem_Icc.mp hj
    change j ≤ 3 at hi
    interval_cases j
    · exact Or.inl (hx.mp (by simpa using h))
    · exact Or.inr (Or.inl (hy.mp h))
    · exact Or.inr (Or.inr (hz.mp h))
  · intro ok
    obtain ⟨sub,last,dv,hx,hy,hz⟩ := maskThree x y z ok
    obtain ⟨S,s,atSite⟩ := (exactMask triple.prime he triple.cut big sub last).mpr dv
    exact ⟨S,s,by simpa using (atSite 1).trans hx,(atSite 2).trans hy,(atSite 3).trans hz⟩

theorem unanchored :
    (let I : Finset ℕ := {3,4,5,11,12,13,15}
     I.Nonempty ∧ I ⊆ Icc 3 15 ∧ 1181 ∣ ∑ j ∈ I, Nat.factorial 16/j) ∧
    (let J : Finset ℕ := {7,9,12,13,19,20}
     J.Nonempty ∧ J ⊆ Icc 4 23 ∧ 20107 ∣ ∑ j ∈ J, Nat.factorial 24/j) := by
  decide +kernel

#print axioms first
#print axioms triple
#print axioms two_bits
#print axioms three_bits
#print axioms unanchored
end Gap287.G28
