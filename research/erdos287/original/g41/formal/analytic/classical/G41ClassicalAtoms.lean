import G41ClassicalTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Order, distinctness and products on lists of fixed positions.
Adjacent comparisons suffice for the late word. -/
noncomputable section
namespace Gap287.G41.Slot
open Finset
open scoped Classical
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

variable {ι : Type} {D : ℝ}

def tag (s : List ι) (D : ℝ) (take : Bool) : Test ι :=
  .prod (fun i => s.count i) D take

def chain : List ι → List (Test ι)
  | [] => []
  | [_] => []
  | i::j::l => .lt j i :: chain (j::l)

def apart : List ι → List (Test ι)
  | [] => []
  | i::l => (l.map fun j => Test.ne i j) ++ apart l

theorem chain_length (s : List ι) : (chain s).length ≤ s.length := by
  induction s with
  | nil => simp [chain]
  | cons i s ih =>
    cases s with
    | nil => simp [chain]
    | cons j s =>
      rw [chain,List.length_cons,List.length_cons]
      omega

theorem apart_length (s : List ι) : (apart s).length ≤ s.length^2 := by
  induction s with
  | nil => simp [apart]
  | cons i s ih =>
    rw [apart,List.length_append,List.length_map,List.length_cons]
    nlinarith

variable [Fintype ι]

theorem tag_prod (s : List ι) (p : ι → ℕ) :
    (∏ i, p i ^ s.count i) = (s.map p).prod := by
  rw [prod_list_map_count]
  symm
  apply prod_subset (subset_univ _)
  intro i _ ni
  rw [List.count_eq_zero_of_not_mem (mt List.mem_toFinset.mpr ni),pow_zero]

theorem tag_sum (s : List ι) : (∑ i, s.count i) = s.length := by
  rw [← List.sum_toFinset_count_eq_length s]
  symm
  apply sum_subset (subset_univ _)
  intro i _ ni
  exact List.count_eq_zero_of_not_mem (mt List.mem_toFinset.mpr ni)

theorem tag_yes (s : List ι) (p : ι → ℕ) (D : ℝ) :
    (tag s D true).holds p ↔ ((s.map p).prod:ℝ) < D := by
  rw [tag,Test.holds,tag_prod]

theorem tag_no (s : List ι) (p : ι → ℕ) (D : ℝ) :
    (tag s D false).holds p ↔ D ≤ ((s.map p).prod:ℝ) := by
  rw [tag,Test.holds,tag_prod,not_lt]

theorem tag_valid {N : ℝ} {s : List ι} (d : 1 < D) (h : D ≤ N)
    (k : s.length ≤ 10^18+2) (take : Bool) :
    (tag s D take).bounded N := by
  rw [tag,Test.bounded,tag_sum]
  exact ⟨d,h,k⟩

theorem holds_cons (a : Test ι) (b : List (Test ι)) (p : ι → ℕ) :
    Holds (a::b) p ↔ a.holds p ∧ Holds b p := List.forall_mem_cons

theorem chain_spec (s : List ι) (p : ι → ℕ) :
    Holds (chain s) p ↔ (s.map p).Pairwise (· > ·) := by
  induction s with
  | nil => simp [chain,Holds]
  | cons i s ih =>
    cases s with
    | nil => simp [chain,Holds]
    | cons j s =>
      rw [chain,holds_cons,Test.holds,ih]
      conv_rhs => rw [List.map_cons,List.pairwise_cons]
      constructor
      · rintro ⟨near,rest⟩
        refine ⟨?_,rest⟩
        rw [List.map_cons,List.forall_mem_cons]
        rw [List.map_cons,List.pairwise_cons] at rest
        exact ⟨near,fun x hx => lt_trans (rest.1 x hx) near⟩
      rintro ⟨a,b⟩
      exact ⟨a _ (by simp),b⟩

theorem apart_spec (s : List ι) (p : ι → ℕ) :
    Holds (apart s) p ↔ (s.map p).Nodup := by
  induction s with
  | nil => simp [apart,Holds]
  | cons i s ih =>
    rw [apart,holds_append,ih,List.map_cons,List.nodup_cons]
    refine and_congr_left fun _ => ?_
    constructor
    · intro h m
      obtain ⟨j,hj,e⟩ := List.mem_map.mp m
      exact (show p i ≠ p j from h _ (List.mem_map_of_mem hj)) e.symm
    intro h t ht
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
    exact fun e : p i = p j => h (List.mem_map.mpr ⟨j,hj,e.symm⟩)

theorem chain_valid (s : List ι) (N : ℝ) : ∀ t ∈ chain s, t.bounded N := by
  induction s with
  | nil => simp [chain]
  | cons i s ih =>
    cases s with
    | nil => simp [chain]
    | cons j s =>
      rw [chain,List.forall_mem_cons]
      exact ⟨trivial,ih⟩

theorem apart_valid (s : List ι) (N : ℝ) : ∀ t ∈ apart s, t.bounded N := by
  induction s with
  | nil => simp [apart]
  | cons i s ih =>
    rw [apart,List.forall_mem_append]
    refine ⟨?_,ih⟩
    intro t ht
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ht
    trivial

#print axioms tag_valid
#print axioms chain_spec
#print axioms apart_spec
end Gap287.G41.Slot
end
