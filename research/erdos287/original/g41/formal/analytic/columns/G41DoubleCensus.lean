import G41DoubleLedger

/-! Count the entire family of exterior records before the second square
by the shared modulus, with no dyadic decomposition of the shift. The
dilation contributes g rotations against a g⁻² short-pair count. -/
noncomputable section
namespace Gap287.G41.Double
open Finset
open scoped Classical
set_option maxHeartbeats 1800000

namespace Census
variable {I O : Type*} {S P K : ℝ} {d s n l : ℕ}

/-- The second reduced short variable must be distinct and in the
same residue class. This condition is valid for distinct target values
at every moving intersection. -/
def matchShort (s l r : ℕ) := l ≠ r ∧ r ≡ l [MOD s]

theorem one (sp : 0 < S) (low : S ≤ s) (hl : l ∈ Icc 1 n) :
    (∑ r ∈ Icc 1 n, mark (matchShort s l r)) ≤ 2*((n:ℝ)/S) := by
  by_cases a : s ≤ n
  · have q := sp.trans_le low
    apply (progress (Q:=matchShort s l) (q:=s) (fun _ _ hi hj => hi.2.trans hj.2.symm)).trans
    have e := div_le_div_of_nonneg_left (Nat.cast_nonneg n) sp low
    have f : 1 ≤ (n:ℝ)/s := (one_le_div q).mpr (Nat.cast_le.mpr a)
    linarith only [e,f]
  have empty (r : ℕ) (hr : r ∈ Icc 1 n) : ¬matchShort s l r := by
    intro h
    have u : r%s = l%s := h.2
    rw [Nat.mod_eq_of_lt ((mem_Icc.mp hr).2.trans_lt (lt_of_not_ge a)),
      Nat.mod_eq_of_lt ((mem_Icc.mp hl).2.trans_lt (lt_of_not_ge a))] at u
    exact h.1 u.symm
  rw [sum_eq_zero (f:=fun r => mark (matchShort s l r)) (fun r hr => by
    rw [mark,ite_eq_right (empty r hr)])]
  positivity

theorem bySize (sp : 0 < S) (low : S ≤ s) (kp : 0 ≤ K) (pd : 0 < d) (N : ℕ) :
    (∑ l ∈ Icc 1 (N/d), ∑ r ∈ Icc 1 (N/d),
      mark (matchShort s l r) * (K*d)) ≤
      (2*K*(N:ℝ)^2/S) * (d:ℝ)⁻¹ := by
  have dp : (0:ℝ) < d := by exact_mod_cast pd
  have e : ((Icc 1 (N/d)).card:ℝ) ≤ (N:ℝ)/d := by
    simpa using (Nat.cast_div_le (α:=ℝ) (m:=N) (n:=d))
  calc
    _ ≤ (N:ℝ)/d * (2*((N:ℝ)/d/S) * (K*d)) := by
      apply sumCap e (by positivity)
      intro l hl
      rw [← sum_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply (one sp low hl).trans
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right Nat.cast_div_le sp.le)
        (by norm_num)
    _ = _ := by field_simp

abbrev Record (I : Type*) := Σ _ : I, Σ _ : ℕ, ℕ × ℕ

def records (U : Finset I) (D N : ℕ) : Finset (Record I) :=
  U.sigma fun _ => (Icc 1 D).sigma fun g => Icc 1 (N/g) ×ˢ Icc 1 (N/g)

def cost (shared : I → ℕ) (K : ℝ) (t : Record I) :=
  mark (matchShort (shared t.1) t.2.2.1 t.2.2.2) * (K*t.2.1)

theorem total {U : Finset I} {D : ℕ} (N : ℕ) (shared : I → ℕ)
    (sp : 0 < S) (kp : 0 ≤ K) (pd : 0 < D)
    (low : ∀ i ∈ U, S ≤ shared i) (num : (U.card:ℝ) ≤ S*P) :
    (∑ t ∈ records U D N, cost shared K t) ≤ 2*P*K*(N:ℝ)^2*(1+Real.log D) := by
  have lg : 0 ≤ Real.log D := Real.log_nonneg (by exact_mod_cast (show 1 ≤ D from pd))
  simp only [records,cost,sum_sigma,sum_product]
  calc
    _ ≤ S*P*((2*K*(N:ℝ)^2/S)*(1+Real.log D)) := by
      apply sumCap num (by positivity)
      intro i hi
      apply le_trans _ (mul_le_mul_of_nonneg_left (harmonic D) (by positivity))
      rw [mul_sum]
      exact sum_le_sum fun g hg =>
        bySize sp (low _ hi) kp (mem_Icc.mp hg).1 N
    _ = _ := by field_simp

theorem cover {X : Type*} (T : Finset X) (V : Finset O) (r : X → O → Prop)
    (b : X → ℝ) (all : ∀ o ∈ V, ∃ x ∈ T, r x o)
    (price : ∀ x ∈ T, (∑ o ∈ V, mark (r x o)) ≤ b x) :
    (V.card:ℝ) ≤ ∑ x ∈ T, b x := by
  apply le_trans _ (sum_le_sum price)
  rw [sum_comm]
  have t := sum_le_sum (s:=V) (f:=fun _ => (1:ℝ)) (g:=fun o => ∑ x ∈ T, mark (r x o))
    (fun o ho => by
      simpa only [mark,ite_true] using
        (markUnion (P:=True) T (fun x => r x o) (fun _ => all o ho)))
  simpa using t

#print axioms one
#print axioms bySize
#print axioms total
#print axioms cover
end Census
end Gap287.G41.Double
