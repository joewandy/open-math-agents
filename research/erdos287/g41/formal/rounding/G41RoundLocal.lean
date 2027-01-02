import G41Model

/-! At one prime, compute the signed average of two row factors,
and independently bound the sum of absolute values over all residues. -/
noncomputable section
namespace Gap287.G41.Rounding
open Finset
set_option maxHeartbeats 1100000

variable {k p : ℕ} {i j : Fin k} {r : Fin k → ℕ}

def value (r : Fin k → ℕ) (p : ℕ) (a : Option (Fin k)) (x : ℕ) : ℝ :=
  match a with
  | none => 1
  | some i => 1/(p:ℝ) - if x = r i then 1 else 0

theorem meanZero (pp : p.Prime) (ri : r i < p) :
    ∑ x ∈ range p, value r p (some i) x = 0 := by
  have pos : (0:ℝ) < p := Nat.cast_pos.mpr pp.pos
  simp only [value,sum_sub_distrib,sum_const,nsmul_eq_mul,card_range,
    sum_ite_eq',if_pos (mem_range.mpr ri)]
  field_simp
  ring

theorem pairedMean (pp : p.Prime) (inj : Function.Injective r)
    (ri : r i < p) (rj : r j < p) :
    ∑ x ∈ range p, value r p (some i) x * value r p (some j) x =
      (p:ℝ)*avg p (some i) (some j) := by
  have pos : (0:ℝ) < p := Nat.cast_pos.mpr pp.pos
  have e : (∑ x ∈ range p, value r p (some i) x * value r p (some j) x) =
      1/(p:ℝ)*(∑ x ∈ range p, value r p (some j) x) - value r p (some j) (r i) := by
    have split (x : ℕ) : value r p (some i) x * value r p (some j) x =
        1/(p:ℝ) * value r p (some j) x - if x = r i then value r p (some j) x else 0 := by
      rw [value,sub_mul,ite_mul,one_mul,zero_mul]
    simp only [split,sum_sub_distrib,← mul_sum,sum_ite_eq',if_pos (mem_range.mpr ri)]
  rw [e,meanZero pp rj,mul_zero,zero_sub,value,avg]
  simp only [inj.eq_iff]
  split <;> field_simp <;> ring

theorem mean (pp : p.Prime) (inj : Function.Injective r) (small : ∀ i, r i < p)
    (a b : Option (Fin k)) :
    (∑ x ∈ range p, value r p a x * value r p b x) / p = avg p a b := by
  rw [div_eq_iff (Nat.cast_pos.mpr pp.pos).ne',mul_comm (avg p a b)]
  cases a <;> cases b
  · simp [value,avg]
  · rename_i j
    simp only [show ∀ x, value r p none x = 1 from fun _ => rfl,
      one_mul,meanZero pp (small j),avg,mul_zero]
  · rename_i i
    simp only [show ∀ x, value r p none x = 1 from fun _ => rfl,
      mul_one,meanZero pp (small i),avg,mul_zero]
  exact pairedMean pp inj (small _) (small _)

theorem valueAbs (pp : p.Prime) (r : Fin k → ℕ) (a : Option (Fin k)) (x : ℕ) :
    |value r p a x| ≤ 1 := by
  have lo : (1:ℝ) ≤ p := by exact_mod_cast pp.pos
  have hi := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) lo
  have pos : (0:ℝ) ≤ 1/p := by positivity
  cases a
  · simp [value]
  rw [value,abs_le]
  split <;> constructor <;> linarith only [hi,pos]

theorem massBound (pp : p.Prime) (ri : r i < p) :
    ∑ x ∈ range p, |value r p (some i) x| ≤ 2 := by
  have pos : (0:ℝ) < p := Nat.cast_pos.mpr pp.pos
  have major (x : ℕ) :
      |value r p (some i) x| ≤ 1/(p:ℝ) + if x = r i then (1:ℝ) else 0 := by
    rw [value,abs_le]
    split <;> constructor <;> linarith only [show (0:ℝ) ≤ 1/p by positivity]
  apply (sum_le_sum (fun x _ => major x)).trans
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,sum_ite_eq',
    if_pos (mem_range.mpr ri)]
  rw [mul_one_div_cancel pos.ne']
  norm_num

theorem pairMass (pp : p.Prime) (small : ∀ i, r i < p)
    {a b : Option (Fin k)} (used : a ≠ none ∨ b ≠ none) :
    ∑ x ∈ range p, |value r p a x * value r p b x| ≤ 2 := by
  rcases used with ha|hb
  · cases a with
    | none => exact (ha rfl).elim
    | some i =>
      apply le_trans _ (massBound pp (small i))
      refine sum_le_sum fun x _ => ?_
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (valueAbs pp _ _ _)
  cases b with
  | none => exact (hb rfl).elim
  | some i =>
    apply le_trans _ (massBound pp (small i))
    refine sum_le_sum fun x _ => ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (valueAbs pp _ _ _)

#print axioms meanZero
#print axioms pairedMean
#print axioms mean
#print axioms valueAbs
#print axioms massBound
#print axioms pairMass
end Gap287.G41.Rounding
