import G41DirectGrid

/-! Label-by-label coverage of the original emitted grid. -/
noncomputable section
namespace Gap287.G41.Price
open Cells
set_option maxHeartbeats 1800000

def Inside (l : List ℝ) (y : List ℕ) :=
  List.Forall₂ (fun t (i : ℕ) => (i:ℝ)/1360 ≤ t ∧ t ≤ ((i:ℝ)+1)/1360) l y

theorem insideCap {l : List ℝ} {xs y : List ℕ} (k : ℕ) (h : y ∈ grid 20 xs)
    (ins : Inside l y) : Within l (emitted k xs y) := by
  induction xs generalizing k y l with
  | nil =>
    simp only [grid,List.mem_singleton] at h
    subst y
    cases ins
    simp [emitted,Within,fullTop]
  | cons i xs ih =>
    obtain ⟨j,hj,hy⟩ := List.mem_flatMap.mp h
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    cases ins with
    | cons b t =>
      have lo := le_trans (by positivity) b.1
      have up := b.2
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at up
      cases k with
      | zero =>
        refine .cons ⟨lo,?_⟩ (ih 0 hz t)
        have bound : (j:ℝ)+1 ≤ 20 := by exact_mod_cast (show j+1 ≤ 20 from List.mem_range.mp hj)
        simp only [tick,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
        linarith only [up,bound]
      | succ k =>
        refine .cons ⟨lo,?_⟩ (ih k hz t)
        simp only [tick,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
        linarith only [up]

private lemma allCount (xs : List ℕ) :
    sumR (grid 20 xs) (fun _ => 1) = (20:ℝ)^xs.length := by
  induction xs with
  | nil => simp [gridEmpty]
  | cons i xs ih =>
    rw [byLabel]
    simp only [ih,sumConst,List.length_range,List.length_cons,pow_succ',Nat.cast_ofNat]

private lemma oneChoice (n j : ℕ) (r : ℝ) (hj : j < n) :
    sumR (List.range n) (fun i => if i=j then r else 0) = r := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sumR,List.range_succ,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton]
    by_cases e : n = j
    · have z : sumR (List.range n) (fun i => if i=j then r else 0) =
          sumR (List.range n) (fun _ => 0) := by
        apply sumCongr
        intro i hi
        have l := List.mem_range.mp hi
        rw [if_neg (show i ≠ j by omega)]
      rw [if_pos e]
      unfold sumR at z
      rw [z]
      simp
    · rw [if_neg e,add_zero]
      exact ih (by omega)

private lemma nilDecode (xs : List ℕ) (i : ℕ) : decode xs 0 i = fullTop xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => simp [decode,fullTop,ih]

private lemma weightedCount (xs : List ℕ) (k i : ℕ) :
    sumR (grid 20 xs) (fun y => if emitted k xs y = decode xs k i then 1 else 0) =
      (20:ℝ)^(xs.length-k) := by
  induction xs generalizing k i with
  | nil => simp [gridEmpty,emitted,decode,fullTop]
  | cons x xs ih =>
    cases k with
    | zero => simpa only [emitted,List.take_zero,List.map_nil,List.drop_zero,List.nil_append,
        nilDecode,if_true,Nat.sub_zero] using allCount (x::xs)
    | succ k =>
      let m := 20^(min k xs.length)
      let j := i/m%20
      have hj : j < 20 := Nat.mod_lt _ (by decide)
      rw [byLabel,List.length_cons,Nat.succ_sub_succ_eq_sub,← oneChoice 20 j ((20:ℝ)^(xs.length-k)) hj]
      apply sumCongr
      intro u _
      by_cases e : u = j
      · rw [if_pos e,← ih k (i%m)]
        apply sumCongr
        intro y _
        simp only [decode,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,emitted,
          List.take_succ_cons,List.map_cons,List.drop_succ_cons,List.cons_append,List.cons.injEq]
        have eq : 100000*(20*x+u+1) = 2000000*x+100000*(i/m%20+1) := by omega
        simp only [eq,m,true_and]
        congr 1
      · rw [if_neg e]
        apply Eq.trans _ (show sumR (grid 20 xs) (fun _ => 0) = 0 by simp [sumConst])
        apply sumCongr
        intro y _
        apply if_neg
        intro same
        simp only [decode,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,emitted,
          List.take_succ_cons,List.map_cons,List.drop_succ_cons,List.cons_append,List.cons.injEq] at same
        apply e
        unfold j m
        omega

private lemma filterCount {α : Type} (s : List α) (f : α → Prop) [DecidablePred f] :
    sumR s (fun y => if f y then 1 else 0) =
      (((s.filter fun y => decide (f y)).length):ℝ) := by
  induction s with
  | nil => simp [sumR]
  | cons x xs ih =>
    unfold sumR at ih ⊢
    by_cases e : f x <;> simp [e,ih,add_comm]

theorem multiplicity (a : Row) (i : Fin a.count) :
    ((pieces a.bins).filter fun y => decide (emitted 3 a.bins y = a.top i)).length =
      20^(a.bins.length-3) := by
  have e := weightedCount a.bins 3 i
  rw [filterCount,gridPieces] at e
  unfold Row.top
  exact_mod_cast e

#print axioms insideCap
#print axioms multiplicity
end Gap287.G41.Price
