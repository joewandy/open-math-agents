import G41Collapse
import G41VertexNumber
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Exact symmetric value at a binary corner, including all label
multiplicities. The common denominator matches the packed evaluation. -/
namespace Gap287.G41.Reverse
set_option maxHeartbeats 4000000

def repetition (x : List ℕ) := ∏ i ∈ x.toFinset, (x.count i).factorial
def common (x : List ℕ) := (x.map (fun q => q*(q+1))).prod

private lemma repeatSplit (q : ℕ) (x : List ℕ) :
    repetition x = (x.count q).factorial *
      ∏ i ∈ x.toFinset.erase q, (x.count i).factorial := by
  by_cases e : q ∈ x
  · exact (Finset.mul_prod_erase _ (fun i => (x.count i).factorial)
      (List.mem_toFinset.mpr e)).symm
  · have a : q ∉ x.toFinset := by simpa using e
    simp [repetition,List.count_eq_zero_of_not_mem e,Finset.erase_eq_of_notMem a]

theorem repetitionCons (q : ℕ) (x : List ℕ) :
    repetition (q::x) = (x.count q+1) * repetition x := by
  rw [repeatSplit q,repeatSplit q x,List.count_cons_self,Nat.factorial_succ,
    List.toFinset_cons,Finset.erase_insert_eq_erase,mul_assoc]
  congr 2
  apply Finset.prod_congr rfl
  intro a ha
  rw [List.count_cons_of_ne (Finset.mem_erase.mp ha).1.symm]

theorem denominator (x : List ℕ) : vertexDen x = common x * repetition x := by
  induction x with
  | nil => simp [vertexDen,common,repetition]
  | cons a x ih =>
    rw [vertexDen,ih,repetitionCons]
    simp only [common,List.map_cons,List.prod_cons]
    ring

theorem repeatPositive (x : List ℕ) : 0 < repetition x := by
  induction x with
  | nil => simp [repetition]
  | cons a x ih => rw [repetitionCons]; positivity

theorem commonPositive {x : List ℕ} (g : good x) : 0 < common x := by
  induction x with
  | nil => exact Nat.zero_lt_one
  | cons a x ih =>
    have p : 0 < a := by have := g a (.head _); omega
    have z := ih (fun i hi => g i (.tail _ hi))
    change 0 < a*(a+1)*common x
    positivity

private lemma beyond (x : List ℕ) (j : ℕ) (h : x.length < j) : coeff x j = 0 := by
  induction x generalizing j with
  | nil => cases j <;> simp_all [coeff]
  | cons a x ih =>
    rw [List.length_cons] at h
    cases j with
    | zero => omega
    | succ j => rw [coeff,ih _ (by omega),ih _ (by omega)]; ring

private lemma runPick (k : ℕ) (f : ℝ → List ℝ → ℝ) :
    pick (List.replicate k 0) f = k * f 0 (List.replicate (k-1) 0) := by
  simpa only [List.append_nil,pickNil,add_zero] using pickRepeat k (0:ℝ) [] f

private lemma cornerStep (q : ℕ) (x : List ℕ) (j k : ℕ) (n : j+k = x.length+1) :
    assign (q::x) (bits j k) =
    j * (weight q 1 * assign x (bits (j-1) k)) +
    k * (weight q 0 * assign x (bits j (k-1))) := by
  rw [assignLabel q x _ ((bitsLength j k).trans n),bits,pickRepeat,runPick]
  rfl

private lemma stepFormula (q : ℕ) (x : List ℕ) (j k : ℕ)
    (n : j+k = x.length+1) (a : 4 ≤ q) :
    assign (q::x) (bits j k) * common (q::x) =
    j * (q:ℝ) * (assign x (bits (j-1) k) * common x) +
    k * ((q:ℝ)+1) * (assign x (bits j (k-1)) * common x) := by
  have p : 0 < q := by omega
  have e : common (q::x) = q*(q+1)*common x := rfl
  rw [cornerStep q x j k n,e]
  push_cast
  unfold weight
  rw [add_zero]
  field_simp

theorem corner {x : List ℕ} (g : good x) (j k : ℕ) (n : j+k=x.length) :
    assign x (bits j k) * common x = (j.factorial:ℝ) * k.factorial * coeff x j := by
  induction x generalizing j k with
  | nil =>
    rw [List.length_nil] at n
    rw [show j=0 by omega,show k=0 by omega]
    simp [bits,assign,common,coeff]
  | cons q x ih =>
    rw [List.length_cons] at n
    have gg : good x := fun i hi => g i (.tail _ hi)
    rw [stepFormula q x j k n (g q (.head _))]
    cases j with
    | zero =>
      cases k with
      | zero => omega
      | succ k =>
        rw [Nat.add_sub_cancel,ih gg 0 k (by omega),coeff,Nat.factorial_succ]
        push_cast
        ring
    | succ j =>
      rw [Nat.add_sub_cancel,ih gg j k (by omega),coeff,Nat.factorial_succ j]
      cases k with
      | zero =>
        rw [beyond x (j+1) (by omega)]
        push_cast
        ring
      | succ k =>
        rw [Nat.add_sub_cancel,ih gg (j+1) k (by omega),Nat.factorial_succ k,Nat.factorial_succ j]
        push_cast
        ring

noncomputable def vertex (x : List ℕ) (j : ℕ) : ℝ :=
  (coeff x j:ℝ) / (common x * (x.length.choose j:ℝ))

/-- The unnormalised assignment sum is at most r! times the exact
vertex value used by the certificate. -/
theorem vertexBound {x : List ℕ} (g : good x) {u : List ℝ} (c : cube u)
    {j : ℕ} {δ : ℝ} (lo : 0 ≤ δ) (hi : δ < 1) (h : u.sum = j+δ)
    (l : u.length = x.length) (a : j ≤ x.length) :
    assign x u ≤ x.length.factorial * vertex x j := by
  have p := commonPositive g
  have b := Nat.choose_pos a
  refine (binaryBound g c lo hi h).trans_eq ?_
  rw [l,vertex,← mul_div_assoc]
  apply (eq_div_iff (by positivity)).mpr
  rw [← mul_assoc,corner g j _ (by omega),← Nat.choose_mul_factorial_mul_factorial a]
  push_cast
  ring

#print axioms repetitionCons
#print axioms denominator
#print axioms repeatPositive
#print axioms commonPositive
#print axioms corner
#print axioms vertexBound
end Gap287.G41.Reverse
