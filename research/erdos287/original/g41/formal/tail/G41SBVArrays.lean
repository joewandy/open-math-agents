import G41SBVList

/-! The leading prime and the labelled tail give a genuine bilinear
sum. Both arrays keep the cofactor mask arising from induction to q. -/
noncomputable section
namespace Gap287.G41.SBV
open Finset Real Substitution BombieriVinogradov.VaughanMeanValue
open scoped Classical
set_option maxHeartbeats 3000000

variable {V : ℝ} {X R d : ℕ} {x : List ℕ}

private theorem tabulate (vp : 0 < V) (x : List ℕ) (h : ℕ → ℂ)
    (cut : ∀ n, X < n → h n = 0) :
    ∑ n ∈ Icc 1 X, (Term.count V x n:ℂ)*h n = ∑ y ∈ lists V x, h y.prod := by
  simp only [Term.count,Switched.fibre,natCast_card_filter,Complex.ofReal_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun y hy => ?_
  simp only [apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero,ite_mul,one_mul,zero_mul,sum_ite_eq]
  by_cases e : y.prod ≤ X
  · exact if_pos (mem_Icc.mpr ⟨prodPositive vp hy,e⟩)
  rw [cut _ (lt_of_not_ge e)]
  simp

private theorem leading (vp : 0 < V) (a : ℕ) (x : List ℕ) (h : ℕ → ℂ)
    (cut : ∀ n, X < n → h n = 0) :
    ∑ n ∈ Icc 1 X, (Term.count V (a::x) n:ℂ)*h n =
      ∑ p ∈ Icc 1 X, ∑ m ∈ Icc 1 X,
        if p ∈ bin V a then (Term.count V x m:ℂ)*h (p*m) else 0 := by
  rw [tabulate vp _ _ cut,sumLists]
  have mov (p : ℕ) (hp : 0 < p) :
      (∑ m ∈ Icc 1 X, (Term.count V x m:ℂ)*h (p*m)) =
      ∑ y ∈ lists V x, h (p::y).prod := by
    simpa only [List.prod_cons] using tabulate (X := X) vp x (fun m => h (p*m))
      (fun m b => cut _ (b.trans_le (Nat.le_mul_of_pos_left m hp)))
  apply sum_congr_of_eq_on_inter
  · intro p hp nh
    have pp := ((memBin vp).mp hp).1.pos
    have big : X < p := lt_of_not_ge (fun c => nh (mem_Icc.mpr ⟨pp,c⟩))
    apply sum_eq_zero
    intro y hy
    rw [List.prod_cons]
    exact cut _ (big.trans_le (Nat.le_mul_of_pos_right _ (prodPositive vp hy)))
  · intro p _ hp
    simp [hp]
  · intro p hp hbin
    simp [hp]
    exact (mov p (mem_Icc.mp hbin).1).symm

def firstArray (V : ℝ) (a r p : ℕ) : ℂ :=
  if p ∈ bin V a ∧ p.Coprime r then 1 else 0

def restArray (V : ℝ) (x : List ℕ) (r m : ℕ) : ℂ :=
  if m.Coprime r then (Term.count V x m:ℂ) else 0

theorem identity (vp : 0 < V) (a : ℕ) (x : List ℕ) (X r : ℕ)
    (χ : DirichletCharacter ℂ d) :
    twist X (Term.count V (a::x)) r χ =
      restrictedBilinearCharacterSum (firstArray V a r) (restArray V x r) X X X d χ := by
  let h (n : ℕ) := if n ≤ X ∧ n.Coprime r then χ (n:ZMod d) else 0
  have cut (n : ℕ) (lt : X < n) : h n = 0 := if_neg fun e => lt.not_ge e.1
  have head : twist X (Term.count V (a::x)) r χ =
      ∑ n ∈ Icc 1 X, (Term.count V (a::x) n:ℂ)*h n := by
    refine sum_congr rfl fun n hn => ?_
    simp [h,(mem_Icc.mp hn).2,mul_ite]
  rw [head,leading vp _ _ _ cut,restrictedBilinearCharacterSum]
  refine sum_congr rfl fun p _ => sum_congr rfl fun m _ => ?_
  by_cases w : p*m ≤ X
  · by_cases hp : p ∈ bin V a <;> by_cases cop : p.Coprime r <;>
      by_cases u : m.Coprime r <;> simp [h,w,Nat.coprime_mul_iff_left,firstArray,restArray,hp,cop,u]
    rw [if_pos ⟨cop,u⟩,if_pos u,if_pos cop]
  simp [h,w]

/-- One list for every profile. Its length is used only for the upper
factorial bound and to ensure that both factors are nonempty. -/
theorem arrays (vp : 0 < V) (cut : (R:ℝ)^2 ≤ exp (0.058*V)) (X : ℕ)
    (hx : x ∈ Switched.negativeSet) :
    ArrayData X R (Term.count V x) := by
  have pr := List.mem_toFinset.mp (mem_filter.mp hx).1
  obtain ⟨_,g,l,_⟩ := Reverse.fullRange.mp pr
  have len := (profileSize pr).2.1
  refine ⟨countPos _ _,countBound vp len g,countRough vp cut g,?_⟩
  cases x with
  | nil => simp at l
  | cons a x =>
    rw [List.length_cons] at len l
    have gt : ∀ b ∈ x, 4 ≤ b := fun b hb => g b (.tail _ hb)
    intro r
    refine ⟨firstArray V a r,restArray V x r,?_,?_,?_,?_,fun _ χ => identity vp _ _ _ _ χ⟩
    · intro m
      unfold firstArray
      split <;> simp
    · intro m
      unfold restArray
      split
      · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (countPos ..)]
        exact countBound vp (by omega) gt m
      simp
    · intro m ne
      have h : m ∈ bin V a := by
        by_contra z
        exact ne (by simp [firstArray,z])
      exact slotLower vp cut (g a (.head _)) h
    · intro m ne
      exact countLower vp cut gt (by omega) m (fun z => ne (by simp [restArray,z]))

#print axioms identity
#print axioms arrays
end Gap287.G41.SBV
