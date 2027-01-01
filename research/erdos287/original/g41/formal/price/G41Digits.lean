import Mathlib.Data.List.Range
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.Ring

/-! Integer convolution with an explicit no-carry proof. Each entry keeps
its entire labelled list of offsets. Equal totals retain their multiplicity. -/
namespace Gap287.G41.Price
set_option maxHeartbeats 1800000

variable {α : Type} {B : ℕ}

def weigh (l : List α) (f : α → ℕ) := (l.map f).sum

theorem linear (l : List α) (f g : α → ℕ) (b : ℕ) :
    weigh l (fun x => f x + g x * b) = weigh l f + weigh l g * b := by
  induction l with
  | nil => simp [weigh]
  | cons x l ih =>
    simp only [weigh,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    ring

theorem weighCongr {l : List α} {f g : α → ℕ} (h : ∀ i ∈ l, f i = g i) :
    weigh l f = weigh l g := by
  unfold weigh
  rw [List.map_congr_left h]

theorem weighMono {l : List α} {f g : α → ℕ} (h : ∀ i ∈ l, f i ≤ g i) :
    weigh l f ≤ weigh l g := by
  induction l with
  | nil => exact le_rfl
  | cons x l ih =>
    exact Nat.add_le_add (h x (.head _)) (ih (fun i hi => h i (.tail _ hi)))

theorem weighMul (l : List α) (f : α → ℕ) (b : ℕ) :
    weigh l (fun x => f x * b) = weigh l f * b := by
  induction l with
  | nil => simp [weigh]
  | cons x l ih =>
    simp only [weigh,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,Nat.add_mul]

private lemma weighZero (l : List α) : weigh l (fun _ => 0) = 0 := by
  induction l <;> simp_all [weigh]

private lemma noCarry (l : List α) (w e : α → ℕ) (h : weigh l w < B) (k : ℕ) :
    weigh l (fun x => if e x < k then w x * B^(e x) else 0) < B^k := by
  have bp : 0 < B := (Nat.zero_le _).trans_lt h
  cases k with
  | zero =>
    simp only [Nat.not_lt_zero,if_false,weighZero,pow_zero,zero_lt_one]
  | succ k =>
    have le : weigh l (fun x => if e x < k+1 then w x * B^(e x) else 0) ≤
        weigh l (fun x => w x * B^k) := by
      apply weighMono
      intro x _
      split
      · rename_i lt
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right bp (Nat.le_of_lt_succ lt))
      · exact Nat.zero_le _
    rw [weighMul] at le
    rw [pow_succ']
    exact le.trans_lt (Nat.mul_lt_mul_of_pos_right h (pow_pos bp _))

/-- Evaluating a nonnegative generating function at B gives exactly the
coefficient at exponent k in the kth digit whenever the total weight is < B. -/
theorem digit (l : List α) (w e : α → ℕ) (h : weigh l w < B) (k : ℕ) :
    weigh l (fun x => w x * B^(e x)) / B^k % B =
      weigh l (fun x => if e x = k then w x else 0) := by
  have bp : 0 < B := (Nat.zero_le _).trans_lt h
  let lo x := if e x < k then w x * B^(e x) else 0
  let hi x := if k ≤ e x then w x * B^(e x-k) else 0
  let cur x := if e x = k then w x else 0
  let rest x := if k < e x then w x * B^(e x-(k+1)) else 0
  have first : weigh l (fun x => w x * B^(e x)) = weigh l lo + weigh l hi * B^k := by
    rw [← linear]
    apply weighCongr
    intro x _
    by_cases a : e x < k
    · simp [lo,hi,a,not_le.mpr a]
    · simp only [lo,hi,a,le_of_not_gt a,if_true,if_false,zero_add]
      rw [mul_assoc,← pow_add,Nat.sub_add_cancel (le_of_not_gt a)]
  have second : weigh l hi = weigh l cur + weigh l rest * B := by
    rw [← linear]
    apply weighCongr
    intro x _
    rcases lt_trichotomy (e x) k with a|a|a
    · simp [hi,cur,rest,a.ne,not_le.mpr a,not_lt.mpr a.le]
    · simp [hi,cur,rest,a]
    · simp only [hi,cur,rest,a.ne',a.le,a,if_true,if_false,zero_add]
      rw [mul_assoc,← pow_succ,show e x - (k+1) + 1 = e x - k by omega]
  have le : weigh l cur < B := by
    apply lt_of_le_of_lt _ h
    apply weighMono
    intro x _
    unfold cur
    split <;> omega
  rw [first,Nat.add_mul_div_right _ _ (pow_pos bp _),
    Nat.div_eq_of_lt (noCarry l w e h k),zero_add,second,Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt le]

private lemma chooseTerm (f : ℕ → ℕ) (n i a : ℕ) (hi : i < n) :
    weigh (List.range n) (fun j => (if i = j then a else 0) * f j) = a*f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [weigh,List.range_succ,List.map_append,List.sum_append]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with l|l
    · simp only [List.map_singleton,List.sum_singleton,l.ne,if_false,zero_mul,add_zero]
      exact ih l
    · subst i
      have z : weigh (List.range n) (fun j => (if n = j then a else 0) * f j) = 0 := by
        apply Eq.trans _ (weighZero (List.range n))
        apply weighCongr
        intro j hj
        have lt := List.mem_range.mp hj
        simp [lt.ne']
      unfold weigh at z
      rw [z]
      simp

/-- A dot product of a histogram against f equals the fully expanded
labelled sum, provided the histogram covers every possible exponent. -/
theorem histogram (l : List α) (w e : α → ℕ) (h : weigh l w < B)
    (n : ℕ) (covers : ∀ t ∈ l, e t < n) (f : ℕ → ℕ) :
    weigh (List.range n) (fun j =>
      weigh l (fun x => w x * B^(e x)) / B^j % B * f j) =
    weigh l (fun x => w x * f (e x)) := by
  have rewriteEach (j : ℕ) := digit l w e h j
  simp only [rewriteEach]
  clear h rewriteEach
  induction l with
  | nil => simp [weigh]
  | cons x xs ih =>
    have step := ih (fun y hy => covers y (.tail _ hy))
    simp only [weigh,List.map_cons,List.sum_cons,add_mul] at step ⊢
    rw [List.sum_map_add,step]
    exact congrArg (· + _) (chooseTerm f n (e x) (w x) (covers _ (.head _)))

#print axioms linear
#print axioms weighCongr
#print axioms weighMono
#print axioms weighMul
#print axioms digit
#print axioms histogram
end Gap287.G41.Price
