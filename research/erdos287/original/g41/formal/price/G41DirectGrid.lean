import G41PriceEval
import G41Grid

/-! Relate every argument of the analytic sum to the original cell order,
including labels after the third. -/
noncomputable section
namespace Gap287.G41.Price
open Cells
set_option maxHeartbeats 2400000

def nFine (a : Row) : ℕ := if a.cuts.isEmpty then 1 else 5
def nGroup (a : Row) : ℕ := if a.cuts.isEmpty then 20 else 4

def eligible (a : Row) := sound a && (a.cuts.isEmpty || decide (a.bins.length ≤ 3))

/-- Split only the first three labels for the ticket lookup. -/
def emitted (k : ℕ) (xs y : List ℕ) :=
  ((y.take k).map (fun i => 100000*(i+1))) ++ fullTop (xs.drop k)

def actual (a : Row) (y : List ℕ) :=
  firstPrice (emitted 3 a.bins y) a.base a.cuts

private lemma zeroDecode (xs : List ℕ) (i : ℕ) : decode xs 0 i = fullTop xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => simp [decode,fullTop,ih]

private lemma ticketIndex {xs y : List ℕ} (hy : y ∈ grid 20 xs) (k : ℕ) :
    ∃ i : Fin (20^(min k xs.length)), decode xs k i = emitted k xs y := by
  induction xs generalizing k y with
  | nil =>
    simp only [grid,List.mem_singleton] at hy
    subst y
    exact ⟨⟨0,by simp⟩,by simp [decode,emitted,fullTop]⟩
  | cons x xs ih =>
    obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp hy
    obtain ⟨ys,hys,rfl⟩ := List.mem_map.mp h
    cases k with
    | zero => exact ⟨⟨0,by simp⟩,by simp [zeroDecode,emitted]⟩
    | succ k =>
      obtain ⟨i,hi⟩ := ih hys k
      let m := 20^(min k xs.length)
      have mp : 0 < m := by unfold m; positivity
      have il : i.val < m := i.isLt
      have jl : j < 20 := List.mem_range.mp hj
      have bound : i.val+j*m < 20^(min (k+1) (x::xs).length) := by
        rw [List.length_cons,show min (k+1) (xs.length+1) = min k xs.length + 1 by omega,
          pow_succ']
        apply lt_of_lt_of_le _ (Nat.mul_le_mul_right m (show j+1 ≤ 20 by omega))
        rw [Nat.add_mul,one_mul]
        omega
      refine ⟨⟨i.val+j*m,bound⟩,?_⟩
      have d : (i.val+j*m)/m%20 = j := by
        rw [Nat.add_mul_div_right _ _ mp,Nat.div_eq_of_lt il,zero_add,Nat.mod_eq_of_lt jl]
      have r : (i.val+j*m)%m = i.val := by
        rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt il]
      simp only [decode,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,emitted,List.take_succ_cons,
        List.map_cons,List.drop_succ_cons,List.cons_append]
      change (2000000*x+100000*((i.val+j*m)/m%20+1)) ::
        decode xs k ((i.val+j*m)%m) = _ :: emitted k xs ys
      rw [d,r,hi,show 2000000*x+100000*(j+1) = 100000*(20*x+j+1) by ring]

theorem cell {a : Row} {y : List ℕ} (hy : y ∈ pieces a.bins) :
    ∃ i : Fin a.count, a.top i = emitted 3 a.bins y ∧ a.level i = actual a y := by
  rw [← gridPieces] at hy
  obtain ⟨i,hi⟩ := ticketIndex hy 3
  exact ⟨i,hi,congrArg (fun x => firstPrice x a.base a.cuts) hi⟩

private lemma groupCap {x y : List ℕ} {m : ℕ} (h : y ∈ grid m x) :
    under (y.map (fun i => 100000*(i+1))) (x.map (fun i => (100000*m)*(i+1))) = true := by
  induction x generalizing y with
  | nil =>
    simp only [grid,List.mem_singleton] at h
    simp [h,under]
  | cons i xs ih =>
    obtain ⟨j,hj,u⟩ := List.mem_flatMap.mp h
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp u
    simp only [List.map_cons,under,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨?_,ih hz⟩
    have jl := List.mem_range.mp hj
    rw [Nat.mul_assoc 100000,Nat.mul_add m i,Nat.mul_one]
    omega

theorem groupCount (a : Row) :
    nGroup a * nFine a = 20 ∧ step a = 100000*nFine a ∧
      0 < nGroup a ∧ 0 < nFine a := by
  unfold nGroup nFine step
  split <;> decide

theorem groupedBoxes (a : Row) : boxes a = grid (nGroup a) a.bins := by
  unfold boxes nGroup
  split
  · exact (gridPieces _).symm
  · generalize a.bins = xs
    induction xs with
    | nil => rfl
    | cons i xs ih => simp only [groups,grid,ih]

theorem regroup (a : Row) (f : List ℕ → ℝ) :
    sumR (pieces a.bins) f = sumR (boxes a) (fun x => sumR (grid (nFine a) x) f) := by
  rw [← gridPieces,groupedBoxes,← gridRefine,(groupCount a).1]

variable {a : Row} {x y : List ℕ}

theorem shapeBounds (e : eligible a = true) :
    sound a = true ∧ a.bins.length ≤ 5 ∧ reps a.bins ∣ 120 ∧
      8000000 + 2000000*(a.bins.sum + a.bins.length) ≤ a.base.price ∧
      ordered a.base.price 77734880 a.cuts = true ∧ Valid a.bins := by
  have h := (Bool.and_eq_true_iff.mp e).1
  have k := h
  simp only [sound,Bool.and_eq_true,decide_eq_true_eq] at k
  refine ⟨h,k.1.1.1,k.1.1.2.1,k.1.1.2.2.1,k.2,?_⟩
  intro i hi
  have l := List.all_eq_true.mp k.1.2 i hi
  simp only [decide_eq_true_eq] at l
  omega

theorem groupedShape (e : eligible a = true) (h : x ∈ boxes a) :
    Valid x ∧ x.length = a.bins.length ∧
    8000000+step a*(x.sum + x.length) ≤ paid a x ∧ paid a x ≤ 77734880 := by
  rw [groupedBoxes] at h
  obtain ⟨_,_,_,lo,o,v⟩ := shapeBounds e
  obtain ⟨n,d,g,_⟩ := groupCount a
  obtain ⟨l,_,hi⟩ := gridBounds h
  obtain ⟨pl,pu⟩ := orderedBounds (cap a x) a.base o
  refine ⟨gridValid g v h,l,le_trans ?_ (lo.trans pl),pu⟩
  apply Nat.add_le_add_left
  apply le_trans (Nat.mul_le_mul_left (step a) hi)
  have q : step a * nGroup a = 2000000 := by
    rw [d,Nat.mul_assoc,Nat.mul_comm (nFine a),n]
  rw [← Nat.mul_assoc,q]

theorem comparePaid (e : eligible a = true) (h : x ∈ boxes a) (hy : y ∈ grid (nFine a) x) :
    paid a x ≤ actual a y ∧ actual a y ≤ 77734880 := by
  have o := (shapeBounds e).2.2.2.2.1
  refine ⟨?_,(orderedBounds _ a.base o).2⟩
  by_cases empty : a.cuts = []
  · simp [paid,actual,empty,firstPrice]
  have al : a.bins.length ≤ 3 := by
    simp only [eligible,Bool.and_eq_true,Bool.or_eq_true,List.isEmpty_iff,decide_eq_true_eq] at e
    exact e.2.resolve_left empty
  have yl : y.length ≤ 3 := by
    rw [(gridBounds hy).1,(groupedShape e h).2.1]
    exact al
  apply priceAnti o
  rw [emitted,List.take_of_length_le yl,List.drop_eq_nil_of_le al]
  simp only [fullTop,List.map_nil,List.append_nil,cap,(groupCount a).2.1]
  exact groupCap hy

#print axioms cell
#print axioms groupCount
#print axioms groupedBoxes
#print axioms regroup
#print axioms shapeBounds
#print axioms groupedShape
#print axioms comparePaid
end Gap287.G41.Price
