import G41WalkExact

/-! Recover the full-profile counts, the uniform loss bound and the
integer budget from a single checked nonnegative sum. -/
namespace Gap287.G41.Reverse
set_option maxHeartbeats 3000000

abbrev checkedCost : ℕ := 35253823002943521454263
def stated : ℕ := 31498 + (120290 + (8891 + (35034 + checkedCost*B)*B)*B)*B

def face (x : List ℕ) : Bool := decide (68-x.sum = 0)
def inside (x : List ℕ) : Bool := !(face x)

def penalized (t : Book) (x : List ℕ) : ℕ :=
  if loss t x = 0 then 0
  else charge t x + if 4 ≤ x.length ∧ loss t x ≤ 312302848295 then 0 else B

def contributing (t : Book) (w : List ℕ → Bool) (x : List ℕ) : Bool :=
  w x && decide (0 < loss t x)

private def bit (b : Bool) : ℕ := if b then 1 else 0

private lemma countCons (x : List ℕ) (xs : List (List ℕ)) (w : List ℕ → Bool) :
    ((x::xs).filter w).length = bit (w x) + (xs.filter w).length := by
  by_cases e : w x
  · rw [List.filter_cons_of_pos e,bit,if_pos e,List.length_cons,Nat.add_comm]
  · rw [List.filter_cons_of_neg e,bit,if_neg e,zero_add]

private lemma single (t : Book) (x : List ℕ) :
    accounted t x =
      bit (face x) + (bit (inside x) + (bit (contributing t face x) +
        (bit (contributing t inside x) + penalized t x * B)*B)*B)*B := by
  unfold accounted bill bit inside face contributing penalized
  by_cases f : 68-x.sum = 0 <;> by_cases l : loss t x = 0
  · simp [f,l]
  · have a := Nat.pos_of_ne_zero l
    simp [f,l,a]
    ring
  · simp [f,l]
  · have a := Nat.pos_of_ne_zero l
    simp [f,l,a]
    ring

theorem digits (t : Book) (xs : List (List ℕ)) :
    (xs.map (accounted t)).sum =
      (xs.filter face).length + ((xs.filter inside).length +
        ((xs.filter (contributing t face)).length +
          ((xs.filter (contributing t inside)).length + (xs.map (penalized t)).sum * B)*B)*B)*B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,single,ih,countCons,countCons,countCons,countCons,
      List.map_cons,List.sum_cons]
    ring

private lemma pull {a b c d : ℕ} (ha : a < B) (hc : c < B)
    (h : a+b*B = c+d*B) : a = c ∧ b = d := by
  have e := congrArg (· % B) h
  simp only [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hc] at e
  subst c
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_right (by decide : 0 < B) (Nat.add_left_cancel h)⟩

private lemma filterBound (w : List ℕ → Bool) : (profiles.filter w).length < B :=
  (List.length_filter_le _ _).trans_lt (crudeLength.trans_lt (by decide))

theorem readout {t : Book} (h : (profiles.map (accounted t)).sum = stated) :
    (profiles.filter face).length = 31498 ∧
    (profiles.filter inside).length = 120290 ∧
    (profiles.filter (contributing t face)).length = 8891 ∧
    (profiles.filter (contributing t inside)).length = 35034 ∧
    (profiles.map (penalized t)).sum = checkedCost := by
  rw [digits,stated] at h
  obtain ⟨a,h⟩ := pull (filterBound _) (by decide : 31498 < B) h
  obtain ⟨b,h⟩ := pull (filterBound _) (by decide : 120290 < B) h
  obtain ⟨c,h⟩ := pull (filterBound _) (by decide : 8891 < B) h
  exact ⟨a,b,c,pull (filterBound _) (by decide : 35034 < B) h⟩

private lemma singleBound {t : Book} {x : List ℕ} {xs : List (List ℕ)}
    (h : x ∈ xs) : penalized t x ≤ (xs.map (penalized t)).sum := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp h with rfl|m
    · exact Nat.le_add_right _ _
    · exact (ih m).trans (Nat.le_add_left _ _)

theorem rangeGuard {t : Book} (h : (profiles.map (penalized t)).sum = checkedCost)
    {x : List ℕ} (m : x ∈ profiles) (neg : 0 < loss t x) :
    4 ≤ x.length ∧ loss t x ≤ 312302848295 := by
  have e := singleBound (t := t) m
  rw [h,penalized,if_neg (Nat.ne_of_gt neg)] at e
  by_contra f
  rw [if_neg f] at e
  have s : checkedCost < B := by decide
  omega

private lemma feeZero (r j a b : ℕ) : fee r j 0 a b = 0 := by
  simp only [fee,mul_zero,zero_mul,zero_add]
  generalize b * Nat.choose r j * 100000000 * Nat.factorial (r-1) * D^(r-1) = n
  by_cases h : 0 < n
  · exact Nat.div_eq_of_lt (by omega)
  · rw [show n = 0 by omega,Nat.div_zero]

theorem chargeTotal {t : Book} (h : (profiles.map (penalized t)).sum = checkedCost) :
    (profiles.map (charge t)).sum = checkedCost := by
  apply Eq.trans _ h
  apply congrArg (fun xs : List ℕ => xs.sum)
  apply List.map_congr_left
  intro x hx
  unfold penalized
  split
  · rename_i e
    rw [charge,e,feeZero]
  · rename_i e
    rw [if_pos (rangeGuard h hx (Nat.pos_of_ne_zero e)),add_zero]

#print axioms digits
#print axioms readout
#print axioms rangeGuard
#print axioms chargeTotal
end Gap287.G41.Reverse
