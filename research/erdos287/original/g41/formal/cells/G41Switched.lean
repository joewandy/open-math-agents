import G41Profiles
import G41Reverse

/-! From a full rough profile, with half-open bins, to the actual
switched placement. No enumeration of negative profiles is assumed. -/
namespace Gap287.G41.Cells
set_option maxHeartbeats 3000000

def InBin (i : ℕ) (α : ℝ) : Prop :=
  4 ≤ i ∧ (i : ℝ) ≤ 68*α ∧ 68*α < (i : ℝ)+1

def Binned (x : List ℕ) (a : List ℝ) : Prop := List.Forall₂ InBin x a

private lemma sums {x : List ℕ} {a : List ℝ} (h : Binned x a) :
    (x.sum : ℝ) ≤ 68*a.sum ∧ 68*a.sum ≤ (x.sum : ℝ)+x.length ∧
    (a ≠ [] → 68*a.sum < (x.sum : ℝ)+x.length) := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    obtain ⟨_,hl,hu⟩ := h
    obtain ⟨lo,hi,_⟩ := ih
    simp only [List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    exact ⟨by linarith,by linarith,fun _ => by linarith⟩

theorem hasBin {x : List ℕ} {a : List ℝ} (h : Binned x a) {i : ℕ} (hi : i ∈ x) :
    ∃ α ∈ a, InBin i α := by
  induction h with
  | nil => simp at hi
  | cons h _ ih =>
    rcases List.mem_cons.mp hi with rfl|h'
    · exact ⟨_,.head _,h⟩
    · obtain ⟨α,hα,u⟩ := ih h'
      exact ⟨α,.tail _ hα,u⟩

theorem support {x : List ℕ} {a : List ℝ} (h : Binned x a)
    (lo : 1 ≤ a.sum) (hi : a.sum ≤ 1+0.0000000001) :
    (∀ i ∈ x, 4 ≤ i) ∧ 68 < x.sum+x.length ∧ x.sum ≤ 68 ∧ x.length ≤ 17 := by
  have all : ∀ i ∈ x, 4 ≤ i := by
    intro i h'
    obtain ⟨_,_,u⟩ := hasBin h h'
    exact u.1
  obtain ⟨s,_,z⟩ := sums h
  have ne : a ≠ [] := by
    rintro rfl
    norm_num at lo
  have low : 68 < x.sum+x.length := by
    have h' : (68 : ℝ) < (x.sum : ℝ) + x.length := by linarith [z ne]
    exact_mod_cast h'
  have high : x.sum < 69 := by
    have h' : (x.sum : ℝ) < 69 := by linarith
    exact_mod_cast h'
  have room := lowerSum all
  exact ⟨all,low,by omega,by omega⟩

/-- The scale is the normalizing log length in base X. Allow a change
in its numerator too, e.g. from an interval lower endpoint. -/
theorem normalized {i : ℕ} {α ν scale : ℝ} (h : InBin i α) (hi : i ≤ 14)
    (sl : 0.99999 ≤ scale) (sh : scale ≤ 1.00001)
    (al : α-0.00001 ≤ scale*ν) (ah : scale*ν ≤ α+0.00001) :
    0.0588 < ν ∧ ν < 0.221 := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  have h₄ : (4 : ℝ) ≤ i := by exact_mod_cast h₁
  have h₅ : (i : ℝ) ≤ 14 := by exact_mod_cast hi
  have pos : 0 < scale := by linarith
  constructor
  · apply lt_of_mul_lt_mul_left _ pos.le
    linarith
  · apply lt_of_mul_lt_mul_left _ pos.le
    linarith

/-- Choose a smallest bin once for the full profile. Any distinguished
occurrence there works on every box satisfying the two scale guards. -/
theorem switchedCoverage {x : List ℕ} {a : List ℝ} (h : Binned x a)
    (lo : 1 ≤ a.sum) (hi : a.sum ≤ 1+0.0000000001) (neg : score x < 0) :
    x.length ≤ 17 ∧ ∃ i ∈ x, (∀ j ∈ x, i ≤ j) ∧ 4 ≤ i ∧ i ≤ 14 ∧
      (∃ α ∈ a, InBin i α) ∧
      ∀ (α ν scale : ℝ), InBin i α → 0.99999 ≤ scale → scale ≤ 1.00001 →
        α-0.00001 ≤ scale*ν → scale*ν ≤ α+0.00001 →
        ∀ t, Cubic true t 0.56986 → ∃ ρ s r d,
          Fits t (ν-0.025-0.000002) 0.56986 ρ s r d := by
  obtain ⟨all,low,high,k⟩ := support h lo hi
  obtain ⟨i,mem,least,il,ih⟩ := negativeMinimum all low high neg
  refine ⟨k,i,mem,least,il,ih,hasBin h mem,?_⟩
  intro α ν scale hi' sl sh al ah t ht
  obtain ⟨nl,nh⟩ := normalized hi' ih sl sh al ah
  exact reversedPrime ht nl.le nh.le

#print axioms hasBin
#print axioms support
#print axioms normalized
#print axioms switchedCoverage
end Gap287.G41.Cells
