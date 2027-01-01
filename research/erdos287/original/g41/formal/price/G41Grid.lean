import G41LogMass

/-! Refinements of a labelled product of intervals. All lists retain
multiplicities, including the empty product at the empty tuple. -/
noncomputable section
namespace Gap287.G41.Price
set_option maxHeartbeats 2400000

variable {α β : Type}

def sumR (s : List α) (f : α → ℝ) := (s.map f).sum

theorem sumCongr {s : List α} {f g : α → ℝ} (h : ∀ i ∈ s, f i = g i) :
    sumR s f = sumR s g := by
  unfold sumR
  rw [List.map_congr_left h]

theorem sumLe {s : List α} {f g : α → ℝ} (h : ∀ i ∈ s, f i ≤ g i) :
    sumR s f ≤ sumR s g := by
  induction s with
  | nil => exact le_rfl
  | cons x xs ih =>
    exact add_le_add (h x (.head _)) (ih (fun i hi => h i (.tail _ hi)))

theorem sumAdd (s : List α) (f g : α → ℝ) :
    sumR s (fun x => f x + g x) = sumR s f + sumR s g := by
  unfold sumR
  exact List.sum_map_add

theorem sumMul (s : List α) (f : α → ℝ) (c : ℝ) :
    sumR s (fun x => f x * c) = sumR s f * c := by
  induction s with
  | nil => simp [sumR]
  | cons x xs ih =>
    simp only [sumR,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,add_mul]

theorem sumLeft (s : List α) (f : α → ℝ) (c : ℝ) :
    sumR s (fun x => c * f x) = c * sumR s f := by
  rw [mul_comm c,← sumMul]
  exact sumCongr (fun _ _ => mul_comm _ _)

theorem sumConst (s : List α) (c : ℝ) : sumR s (fun _ => c) = s.length * c := by
  induction s with
  | nil => simp [sumR]
  | cons x xs ih =>
    simp only [sumR,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,
      Nat.cast_one] at ih ⊢
    rw [ih]
    ring

theorem sumCast (s : List α) (w : α → ℕ) :
    (weigh s w : ℝ) = sumR s (fun x => (w x : ℝ)) := by
  induction s with
  | nil => simp [sumR,weigh]
  | cons x xs ih =>
    simp only [sumR,weigh,List.map_cons,List.sum_cons,Nat.cast_add] at ih ⊢
    rw [ih]

theorem sumFlat (s : List α) (g : α → List β) (w : β → ℝ) :
    sumR (s.flatMap g) w = sumR s (fun i => sumR (g i) w) := by
  induction s with
  | nil => simp [sumR]
  | cons x s ih =>
    simp only [sumR,List.flatMap_cons,List.map_append,List.sum_append,
      List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]

theorem sumMap (s : List α) (g : α → β) (w : β → ℝ) :
    sumR (s.map g) w = sumR s (fun i => w (g i)) := by
  simp only [sumR,List.map_map,Function.comp_def]

theorem sumSwap (s : List α) (t : List β) (f : α → β → ℝ) :
    sumR s (fun i => sumR t (f i)) = sumR t (fun j => sumR s (fun i => f i j)) := by
  induction s with
  | nil => simp [sumR]
  | cons x xs ih =>
    change sumR t (f x) + sumR xs (fun i => sumR t (f i)) =
      sumR t (fun j => f x j + sumR xs (fun i => f i j))
    rw [sumAdd,ih]

def grid (n : ℕ) : List ℕ → List (List ℕ)
  | [] => [[]]
  | b::xs => (List.range n).flatMap fun j => (grid n xs).map (fun y => (n*b+j)::y)

theorem byLabel (m i : ℕ) (xs : List ℕ) (f : List ℕ → ℝ) :
    sumR (grid m (i::xs)) f =
      sumR (List.range m) (fun j => sumR (grid m xs) (fun y => f ((m*i+j)::y))) := by
  rw [grid,sumFlat]
  simp only [sumMap]

theorem gridEmpty (m : ℕ) (f : List ℕ → ℝ) : sumR (grid m []) f = f [] := by
  simp [grid,sumR]

private lemma rangeAppend (m n : ℕ) (f : ℕ → ℝ) :
    sumR (List.range (m+n)) f =
      sumR (List.range m) f + sumR (List.range n) (fun j => f (m+j)) := by
  induction n with
  | zero => simp [sumR]
  | succ n ih =>
    simp only [sumR,← Nat.add_assoc,List.range_succ,List.map_append,List.sum_append,
      List.map_singleton,List.sum_singleton] at ih ⊢
    rw [ih,add_assoc]

private lemma ranges (m n : ℕ) (f : ℕ → ℝ) :
    sumR (List.range (m*n)) f =
      sumR (List.range m) (fun i => sumR (List.range n) (fun j => f (n*i+j))) := by
  induction m with
  | zero => simp [sumR]
  | succ m ih =>
    rw [Nat.succ_mul,rangeAppend,ih]
    simp only [List.range_succ,sumR,List.map_append,List.sum_append,
      List.map_singleton,List.sum_singleton,mul_comm m n]

/-- Refining each of m equal groups into n consecutive equal intervals
is the same labelled sum as using the m*n intervals in one pass. -/
theorem gridRefine (m n : ℕ) (xs : List ℕ) (f : List ℕ → ℝ) :
    sumR (grid (m*n) xs) f = sumR (grid m xs) (fun x => sumR (grid n x) f) := by
  induction xs generalizing f with
  | nil => simp [gridEmpty]
  | cons b xs ih =>
    rw [byLabel,ranges,byLabel]
    apply sumCongr
    intro i _
    simp only [byLabel]
    rw [sumSwap (grid m xs) (List.range n)]
    apply sumCongr
    intro j _
    rw [ih]
    rw [show m*n*b+(n*i+j) = n*(m*b+i)+j by ring]

theorem gridPieces (xs : List ℕ) : grid 20 xs = pieces xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [grid,pieces,ih]

theorem gridValid {m : ℕ} {x y : List ℕ} (p : 0 < m) (v : Valid x) (h : y ∈ grid m x) :
    Valid y := by
  induction x generalizing y with
  | nil =>
    simp only [grid,List.mem_singleton] at h
    simp [Valid,h]
  | cons i xs ih =>
    obtain ⟨j,_,hy⟩ := List.mem_flatMap.mp h
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    have ip := v i (.head _)
    have l := ih (fun t ht => v t (.tail _ ht)) hz
    intro t ht
    rcases List.mem_cons.mp ht with rfl|a
    · positivity
    · exact l t a

theorem gridBounds {m : ℕ} {x y : List ℕ} (h : y ∈ grid m x) :
    y.length = x.length ∧ m*x.sum ≤ y.sum ∧ y.sum + y.length ≤ m*(x.sum + x.length) := by
  induction x generalizing y with
  | nil =>
    simp only [grid,List.mem_singleton] at h
    simp [h]
  | cons i xs ih =>
    obtain ⟨j,hj,hy⟩ := List.mem_flatMap.mp h
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    obtain ⟨len,lo,hi⟩ := ih hz
    have bound := List.mem_range.mp hj
    simp only [List.length_cons,List.sum_cons,Nat.mul_add,Nat.mul_one] at hi ⊢
    omega

#print axioms sumCongr
#print axioms sumLe
#print axioms sumAdd
#print axioms sumMul
#print axioms sumLeft
#print axioms sumConst
#print axioms sumCast
#print axioms sumFlat
#print axioms sumMap
#print axioms sumSwap
#print axioms byLabel
#print axioms gridEmpty
#print axioms gridRefine
#print axioms gridPieces
#print axioms gridValid
#print axioms gridBounds
end Gap287.G41.Price
