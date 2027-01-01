import G41Binding

/-! At each labelled prime choose it or omit it. Deleting one occurrence
from the requested row is injective on the rows containing that bin, up
to permutation. Thus separated rows request at most 2^k subsets in all. -/
namespace Gap287.G41.Switched
open Reverse
set_option maxHeartbeats 3200000

private def separated (Y : List (List ℕ)) : Prop :=
  Y.Pairwise fun y z => ¬y.Perm z

private def tally (x : List ℕ) (Y : List (List ℕ)) :=
  (Y.map (choices x)).sum

private def tails (q : ℕ) (Y : List (List ℕ)) :=
  (Y.filter fun y => decide (q ∈ y)).map fun y => y.erase q

private lemma keepSeparated (q : ℕ) {Y : List (List ℕ)} (h : separated Y) :
    separated (tails q Y) := by
  induction Y with
  | nil => simp [separated,tails]
  | cons y Y ih =>
    obtain ⟨u,v⟩ := List.pairwise_cons.mp h
    by_cases a : q ∈ y
    · rw [tails,List.filter_cons_of_pos (by simp [a]),List.map_cons]
      apply List.pairwise_cons.mpr
      refine ⟨?_,ih v⟩
      intro t ht e
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht
      obtain ⟨m,b⟩ := List.mem_filter.mp hz
      exact u z m (((List.perm_cons_erase a).trans (e.cons q)).trans
        (List.perm_cons_erase (of_decide_eq_true b)).symm)
    · rw [tails,List.filter_cons_of_neg (by simp [a])]
      exact ih v

private lemma rowPerm {y z : List ℕ} (p : y.Perm z) (x : List ℕ) :
    choices x y = choices x z := by
  have e : y.toFinset = z.toFinset := by
    ext i
    rw [List.mem_toFinset,List.mem_toFinset,p.mem_iff]
  rw [choices,choices,e]
  apply Finset.prod_congr rfl
  intro i _
  rw [p.count_eq]

private lemma branch (q : ℕ) (x : List ℕ) (Y : List (List ℕ)) :
    tally (q::x) Y = tally x Y + tally x (tails q Y) := by
  induction Y with
  | nil => rfl
  | cons y Y ih =>
    have cons (u z : List ℕ) (T : List (List ℕ)) :
        tally u (z::T) = choices u z + tally u T := rfl
    rw [cons,cons,ih]
    by_cases a : q ∈ y
    · have d : tails q (y::Y) = y.erase q :: tails q Y := by
        rw [tails,List.filter_cons_of_pos (by simp [a]),List.map_cons]; rfl
      rw [d,cons,rowPerm (List.perm_cons_erase a),pascal,
        ← rowPerm (List.perm_cons_erase a)]
      omega
    · have d : tails q (y::Y) = tails q Y := by
        rw [tails,List.filter_cons_of_neg (by simp [a])]; rfl
      have u : choices (q::x) y = choices x y := by
        apply Finset.prod_congr rfl
        intro j hj
        have e : q ≠ j := by rintro rfl; exact a (List.mem_toFinset.mp hj)
        rw [List.count_cons_of_ne e]
      rw [d,u,add_assoc]

private lemma emptyBound {Y : List (List ℕ)} (h : separated Y) :
    tally [] Y ≤ 1 ∧ ([] ∉ Y → tally [] Y = 0) := by
  induction Y with
  | nil => exact ⟨by decide,fun _ => rfl⟩
  | cons y Y ih =>
    obtain ⟨u,v⟩ := List.pairwise_cons.mp h
    have cons : tally [] (y::Y) = choices [] y + tally [] Y := rfl
    rw [cons]
    cases y with
    | nil =>
      have no : [] ∉ Y := fun m => u _ m (.refl _)
      rw [(ih v).2 no]
      exact ⟨by simp [choices],fun b => (b (.head _)).elim⟩
    | cons i y =>
      have z : choices [] (i::y) = 0 := by
        apply Finset.prod_eq_zero (List.mem_toFinset.mpr (List.Mem.head _))
        simp
      rw [z,zero_add]
      exact ⟨(ih v).1,fun b => (ih v).2 (fun m => b (.tail _ m))⟩

private lemma totalBound (x : List ℕ) {Y : List (List ℕ)} (h : separated Y) :
    tally x Y ≤ 2^x.length := by
  induction x generalizing Y with
  | nil => simpa using (emptyBound h).1
  | cons q x ih =>
    rw [branch,List.length_cons,pow_succ,mul_two]
    exact Nat.add_le_add (ih h) (ih (keepSeparated q h))

/-- A comparison key for the actual row order. Only strict increase
is used, so the argument needs no global injectivity of this encoding. -/
private def key (y : List ℕ) :=
  y.reverse.foldl (fun n i => 17*n+i) 0 * 17^(5-y.length)

private def increasing : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | m, y::Y => decide (m ≤ key y) && increasing (key y+1) Y

private lemma order {i : ℕ} {y : List ℕ} (h : ordered i y = true) :
    y.Pairwise (· ≥ ·) := by
  induction y generalizing i with
  | nil => simp
  | cons q y ih =>
    rw [ordered,Bool.and_eq_true] at h
    exact List.pairwise_cons.mpr ⟨fun _ m => (orderBounds h.2 m).2,ih h.2⟩

private lemma increasingSeparated {m : ℕ} {Y : List (List ℕ)} (h : increasing m Y = true)
    (s : ∀ y ∈ Y, ordered 16 y = true) : separated Y ∧ ∀ y ∈ Y, m ≤ key y := by
  induction Y generalizing m with
  | nil => simp [separated]
  | cons y Y ih =>
    rw [increasing,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨a,b⟩ := ih h.2 (fun z u => s z (.tail _ u))
    refine ⟨List.pairwise_cons.mpr ⟨?_,a⟩,?_⟩
    · intro z hz p
      have e := p.eq_of_pairwise' (order (s y (.head _))) (order (s z (.tail _ hz)))
      exact (Nat.ne_of_lt (b z hz)) (congrArg key e)
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact h.1
      · exact h.1.trans ((Nat.le_succ _).trans (b z hz))

set_option maxRecDepth 32000 in
private lemma signedOrder : increasing 0 (Cells.table.map Prod.fst) = true := by
  decide +kernel

private lemma signedSeparated : separated (Cells.table.map Prod.fst) := by
  apply (increasingSeparated signedOrder ?_).1
  intro y hy
  obtain ⟨w,m,rfl⟩ := List.mem_map.mp hy
  exact (signedLegal w m).1

set_option maxRecDepth 32000 in
theorem absoluteCoefficient :
    (∀ w ∈ Cells.table, w.2.natAbs ≤ 100000000) ∧
      ([],100000000) ∈ Cells.table := by
  have h : Cells.table.all (fun w => decide (w.2.natAbs ≤ 100000000)) = true := by
    decide +kernel
  exact ⟨fun w m => of_decide_eq_true (List.all_eq_true.mp h w m),List.Mem.head _⟩

private lemma totalCost (x : List ℕ) {T : Book} (h : ∀ w ∈ T, w.2.natAbs ≤ 100000000) :
    |value T x| ≤ 100000000*(tally x (T.map Prod.fst):ℤ) := by
  induction T with
  | nil => simp [value,tally]
  | cons w T ih =>
    have a := h w (.head _)
    have b : |w.2| ≤ 100000000 := abs_le.mpr ⟨by omega,by omega⟩
    have c := mul_le_mul_of_nonneg_right b (Int.natCast_nonneg (choices x w.1))
    have d := ih (fun z m => h z (.tail _ m))
    change |w.2*(choices x w.1:ℤ) + value T x| ≤
      100000000*((choices x w.1 + tally x (T.map Prod.fst):ℕ):ℤ)
    rw [Int.natCast_add,mul_add]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
    exact add_le_add c d

theorem absoluteScore (x : List ℕ) :
    |Cells.score x| ≤ (100000000:ℤ)*2^x.length := by
  rw [← signedScore]
  apply le_trans (totalCost x absoluteCoefficient.1)
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast totalBound x signedSeparated) (by norm_num)

theorem crudeCorrection (x : List ℕ) :
    Cells.correction x ≤ (100000000:ℤ)*2^x.length :=
  max_le (by positivity) ((neg_le_abs _).trans (absoluteScore x))

#print axioms absoluteCoefficient
#print axioms absoluteScore
#print axioms crudeCorrection
end Gap287.G41.Switched
