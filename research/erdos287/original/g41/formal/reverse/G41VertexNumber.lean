import G41Book

/-! Exact packed evaluation of the symmetric vertex numerator.
The coefficient of t^j in the product of (q+1+q*t) is an integer. -/
namespace Gap287.G41.Reverse
set_option maxHeartbeats 3200000

def coeff : List ℕ → ℕ → ℕ
  | [], 0 => 1
  | [], _+1 => 0
  | q::x, 0 => (q+1)*coeff x 0
  | q::x, j+1 => (q+1)*coeff x (j+1) + q*coeff x j

def packed : List ℕ → ℕ
  | [] => 1
  | q::x => packed x * (q+1+B*q)

def vertexDen : List ℕ → ℕ
  | [] => 1
  | q::x => vertexDen x * q * (q+1) * (x.count q + 1)

private lemma bound {x : List ℕ} (h : ∀ i ∈ x, i ≤ 68) (j : ℕ) :
    coeff x j ≤ 137^x.length := by
  induction x generalizing j with
  | nil => cases j <;> simp [coeff]
  | cons q x ih =>
    have qh := h q (.head _)
    have tail : ∀ i ∈ x, i ≤ 68 := fun i hi => h i (.tail _ hi)
    rw [List.length_cons,pow_succ']
    cases j with
    | zero =>
      rw [coeff]
      exact Nat.mul_le_mul (by omega) (ih tail 0)
    | succ j =>
      rw [coeff]
      calc
        _ ≤ (q+1)*137^x.length + q*137^x.length :=
          Nat.add_le_add (Nat.mul_le_mul_left _ (ih tail _)) (Nat.mul_le_mul_left _ (ih tail _))
        _ ≤ _ := by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)

theorem coefficientBound {x : List ℕ} (h : ∀ i ∈ x, i ≤ 68) (n : x.length ≤ 17) (j : ℕ) :
    coeff x j < B :=
  (bound h j).trans_lt ((Nat.pow_le_pow_right (by decide : 0 < 137) n).trans_lt (by decide))

private lemma divStep {p k : ℕ} :
    p / B^(k+1) = p / B^k / B := by rw [pow_succ,Nat.div_div_eq_div_mul]

private lemma below {u v : ℕ} (a : u < B) : (u+B*v)/B = v := by
  rw [Nat.add_mul_div_left _ _ (by decide : 0 < B),Nat.div_eq_of_lt a,zero_add]

private lemma zeroDigit {x : List ℕ} (q : ℕ) (h : (q+1)*coeff x 0 < B)
    (e : packed x = coeff x 0 + B*(packed x/B)) :
    packed (q::x) = coeff (q::x) 0 + B*((q+1)*(packed x/B) + q*packed x) ∧
    packed (q::x)/B = (q+1)*(packed x/B) + q*packed x := by
  have a : packed (q::x) = coeff (q::x) 0 + B*((q+1)*(packed x/B) + q*packed x) := by
    rw [packed,coeff]
    calc
      _ = (q+1)*packed x + B*q*packed x := by ring
      _ = (q+1)*(coeff x 0+B*(packed x/B)) + B*q*packed x := by rw [← e]
      _ = _ := by ring
  exact ⟨a,by rw [a]; exact below h⟩

private lemma quotient {x : List ℕ} {q : ℕ}
    (h : ∀ j, coeff (q::x) j < B)
    (e : ∀ j, packed x / B^j = coeff x j + B*(packed x / B^(j+1))) (j : ℕ) :
    packed (q::x) / B^(j+1) = (q+1)*(packed x/B^(j+1)) + q*(packed x/B^j) := by
  induction j with
  | zero =>
    simpa using (zeroDigit (x := x) q (h 0) (by simpa using e 0)).2
  | succ j ih =>
    rw [divStep (k := j+1),ih]
    have a : (q+1)*(packed x/B^(j+1)) + q*(packed x/B^j) =
        coeff (q::x) (j+1) + B*((q+1)*(packed x/B^(j+1+1)) + q*(packed x/B^(j+1))) := by
      calc
        _ = (q+1)*(coeff x (j+1)+B*(packed x / B^(j+1+1))) +
            q*(coeff x j+B*(packed x / B^(j+1))) := by rw [← e (j+1),← e j]
        _ = _ := by rw [coeff]; ring
    rw [a]
    exact below (h _)

private lemma expand {x : List ℕ} (h : ∀ i ∈ x, i ≤ 68) (n : x.length ≤ 17) (j : ℕ) :
    packed x / B^j = coeff x j + B*(packed x / B^(j+1)) := by
  induction x generalizing j with
  | nil =>
    have p (k : ℕ) : 1 < B^(k+1) :=
      lt_of_lt_of_le (by decide : 1 < B) (by
        simpa using Nat.pow_le_pow_right (by decide : 0 < B) (Nat.succ_le_succ (Nat.zero_le k)))
    cases j with
    | zero => rfl
    | succ j => rw [packed,coeff,Nat.div_eq_of_lt (p _),Nat.div_eq_of_lt (p _)]; simp
  | cons q x ih =>
    have b := coefficientBound h n
    have e := ih (fun i hi => h i (.tail _ hi)) ((Nat.le_succ _).trans n)
    cases j with
    | zero =>
      obtain ⟨a,d⟩ := zeroDigit (x := x) q (b 0) (by simpa using e 0)
      rw [pow_zero,Nat.div_one,pow_one,d]
      exact a
    | succ j =>
      rw [quotient b e (j+1),quotient b e j,coeff]
      calc
        _ = (q+1)*(coeff x (j+1)+B*(packed x / B^(j+1+1))) +
            q*(coeff x j+B*(packed x / B^(j+1))) := by rw [← e (j+1),← e j]
        _ = _ := by ring

theorem vertexDigit {x : List ℕ} (h : ∀ i ∈ x, i ≤ 68) (n : x.length ≤ 17) (j : ℕ) :
    packed x / B^j % B = coeff x j := by
  rw [expand h n,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (coefficientBound h n j)]

#print axioms coefficientBound
#print axioms vertexDigit
end Gap287.G41.Reverse
