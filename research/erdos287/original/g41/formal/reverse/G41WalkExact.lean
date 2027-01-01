import G41Walk

/-! Proof of the recursive evaluator against the complete list and the
uncompressed multiset formula. -/
namespace Gap287.G41.Reverse
set_option maxHeartbeats 4000000

def loss (t : Book) (x : List ℕ) := (-value t x).toNat

def charge (t : Book) (x : List ℕ) :=
  fee x.length (68-x.sum) (loss t x) (coeff x (68-x.sum)) (vertexDen x)

def accounted (t : Book) (x : List ℕ) :=
  bill x.length (68-x.sum) (loss t x) (charge t x)

def retained (t : Book) (x : List ℕ) := if kept x then accounted t x else 0

/-- x is the current tail, already visited from largest to smallest.
The book agrees on all possible subsequent smaller bins. -/
structure State (t₀ t : Book) (x : List ℕ) (q : ℕ) : Prop where
  short : x.sum ≤ 68
  limits : ∀ i ∈ x, q ≤ i ∧ i ≤ 68
  shape : legal t
  budget : mass t ≤ 2^x.length * 1099511627776
  exact : ∀ y : List ℕ, (∀ i ∈ y, i ≤ q) → value t y = value t₀ (y ++ x)

private lemma init {t : Book} (h : legal t) (b : mass t ≤ 1099511627776) :
    State t t [] 68 :=
  ⟨by simp,by simp,h,by simpa using b,by simp⟩

private lemma small {t₀ t : Book} {x : List ℕ} {q : ℕ}
    (a : State t₀ t x q) (n : x.length ≤ 17) : mass t < Q := by
  have h := Nat.mul_le_mul_right 1099511627776 (Nat.pow_le_pow_right (by decide : 0 < 2) n)
  exact a.budget.trans_lt (h.trans_lt (by decide))

theorem nextState {t₀ t : Book} {x : List ℕ} {q i : ℕ}
    (a : State t₀ t x q) (lo : 4 ≤ i) (hq : i ≤ q) (hi : i ≤ 68-x.sum) :
    State t₀ (updated i t) (i::x) i := by
  have base := a.short
  refine ⟨by rw [List.sum_cons]; omega,?_,?_,?_,?_⟩
  · intro j hj
    rcases List.mem_cons.mp hj with e|h
    · omega
    · exact ⟨hq.trans (a.limits j h).1,(a.limits j h).2⟩
  · unfold updated
    split
    · exact legalStep a.shape
    · exact a.shape
  · rw [List.length_cons,pow_succ',mul_assoc]
    unfold updated
    split
    · exact (massStep _ _).trans (Nat.mul_le_mul_left 2 a.budget)
    · have z := a.budget
      omega
  · intro y hy
    rw [stepValue a.shape lo hy]
    have s : value t (i::y) = value t (y++[i]) := by
      unfold value
      congr 1
      apply List.map_congr_left
      intro w _
      unfold amount choices
      have m (j : ℕ) : (i::y).count j = (y++[i]).count j := by
        rw [List.count_cons,List.count_append,List.count_singleton]
      simp only [m]
    rw [s,a.exact,List.append_assoc,List.singleton_append]
    intro j hj
    rcases List.mem_append.mp hj with m|m
    · exact (hy j m).trans hq
    · simp at m
      subst j
      exact hq

private lemma oneCharge {t₀ t : Book} {x : List ℕ} {q : ℕ}
    (a : State t₀ t x q) (n : x.length ≤ 17) :
    summand x.length (68-x.sum) (word t 0) (packed x) (vertexDen x) = retained t₀ x := by
  have z : value t [] = value t₀ x := a.exact [] (by simp)
  unfold summand
  rw [lossExact (small a n),z,vertexDigit (fun i hi => (a.limits i hi).2) n]
  by_cases k : 68-x.sum < x.length
  · by_cases h : 2 ≤ x.length <;> simp [k,h,retained,kept,accounted,charge,loss]
  · simp [k,retained,kept]

private lemma sumBranches (f : List ℕ → ℕ) (n k j : ℕ) :
    (((List.range k).flatMap fun i =>
      (catalogue n (j-(i+4)) (i+4)).map ((i+4)::·)).map f).sum =
      sweep (fun i => ((catalogue n (j-i) i).map fun y => f (i::y)).sum) k := by
  induction k with
  | zero => simp [sweep]
  | succ k ih =>
    rw [List.range_succ,List.flatMap_append,List.map_append,List.sum_append,ih,
      List.flatMap_singleton,List.map_map,sweep]
    rfl

private lemma sameSweep {f g : ℕ → ℕ} {k : ℕ}
    (h : ∀ i, 4 ≤ i → i ≤ k+3 → f i = g i) : sweep f k = sweep g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [sweep,sweep,ih (fun i lo hi => h i lo (by omega)),h _ (by omega) (by omega)]

theorem walkSemantics {t₀ t : Book} {x : List ℕ} {q n : ℕ}
    (a : State t₀ t x q) (hn : x.length+n ≤ 17) :
    walk n x.length (68-x.sum) q (x.count q) (packed x) (vertexDen x) (word t) =
      ((catalogue n (68-x.sum) q).map fun y => retained t₀ (y.reverse++x)).sum := by
  induction n generalizing t x q with
  | zero =>
    rw [walk,oneCharge a (by omega),catalogue]
    simp
  | succ n ih =>
    rw [walk,oneCharge a (by omega),catalogue,List.map_cons,List.sum_cons,sumBranches]
    apply congrArg (retained t₀ x + ·)
    apply sameSweep
    intro i lo hi
    have hq : i ≤ q := by omega
    have hj : i ≤ 68-x.sum := by omega
    have eq : (if i=q then x.count q+1 else 1) = x.count i + 1 := by
      split
      · rename_i e
        rw [e]
      · rename_i e
        have miss : i ∉ x := fun h => e (le_antisymm hq (a.limits i h).1)
        rw [List.count_eq_zero_of_not_mem miss]
    have g := ih (nextState a lo hq hj) (by rw [List.length_cons]; omega)
    rw [List.length_cons,List.sum_cons,List.count_cons_self,packed,vertexDen] at g
    rw [show 68-(i+x.sum) = 68-x.sum-i by omega] at g
    dsimp only
    rw [stepWord lo a.shape (small a (by omega)),eq,g]
    simp [List.append_assoc]

private lemma filtered (t : Book) (xs : List (List ℕ)) :
    (xs.map fun y => retained t (y.reverse++[])).sum =
    (((xs.map List.reverse).filter kept).map (accounted t)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,ih,List.map_cons,List.append_nil]
    by_cases h : kept x.reverse
    · rw [List.filter_cons_of_pos h,List.map_cons,List.sum_cons,retained,if_pos h]
    · rw [List.filter_cons_of_neg h,retained,if_neg h,zero_add]

theorem allCharges {t : Book} (h : legal t) (b : mass t ≤ 1099511627776) :
    sweep (bucket (word t)) 65 = (profiles.map (accounted t)).sum := by
  have z := walkSemantics (n := 17) (init h b) (by decide)
  rw [filtered] at z
  rw [← splitWalk]
  exact z

#print axioms nextState
#print axioms walkSemantics
#print axioms allCharges
end Gap287.G41.Reverse
