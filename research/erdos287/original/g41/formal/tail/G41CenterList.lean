import G41CenterThin

/-! In the product estimate retain the first prime of the actual sorted
profile as the short variable, keeping every order of the other labels.
Vanishing at the upper cut allows the prime variable to run through the
whole bin. No squarefree hypothesis is needed. -/
noncomputable section
namespace Gap287.G41.Ordered
open Finset Real Substitution Switched
open scoped Classical
set_option maxHeartbeats 2400000

variable {V x : ℝ} {j : ℕ} {y : List ℕ} {X : ℕ}

theorem head (m : y ∈ negativeSet) : ∃ a z, y = a::z ∧ 4 ≤ a ∧ a ≤ 14 := by
  obtain ⟨h,neg⟩ := mem_filter.mp m
  obtain ⟨ord,g,k,s,b⟩ := Reverse.fullRange.mp (List.mem_toFinset.mp h)
  cases y with
  | nil => simp at k
  | cons a z =>
    obtain ⟨i,mi,_,_,u⟩ := Cells.negativeMinimum g b s neg
    have ai : a ≤ i := by
      rcases List.mem_cons.mp mi with rfl|q
      · exact le_rfl
      · exact (List.pairwise_cons.mp ord).1 _ q
    exact ⟨a,z,rfl,g a (.head _),ai.trans u⟩

theorem rates (v : 0 < V) (m : y ∈ negativeSet) (n : ℕ) :
    Term.count V y n ∈ Set.Icc (0:ℝ) (10^16) := by
  have h := List.mem_toFinset.mp (mem_filter.mp m).1
  exact ⟨SBV.countPos _ _ _,SBV.countBound v (profileSize h).2.1
    (Reverse.fullRange.mp h).2.1 _⟩

theorem table (vp : 0 < V) (y : List ℕ) (h : ℕ → ℝ)
    (cut : ∀ n, X < n → h n = 0) :
    ∑ n ∈ Icc 1 X, Term.count V y n*h n = ∑ t ∈ lists V y, h t.prod := by
  simp only [Term.count,Switched.fibre,natCast_card_filter,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun t ht => ?_
  simp only [ite_mul,one_mul,zero_mul,sum_ite_eq]
  by_cases e : t.prod ≤ X
  · exact ite_eq_left (mem_Icc.mpr ⟨prodPositive vp ht,e⟩)
  rw [cut _ (lt_of_not_ge e)]
  simp

theorem pair (vp : 0 < V) (a : ℕ) (y : List ℕ) (h : ℕ → ℝ)
    (cut : ∀ n, X < n → h n = 0) :
    ∑ n ∈ Icc 1 X, Term.count V (a::y) n * h n =
      ∑ m ∈ Icc 1 X, ∑ p ∈ bin V a, Term.count V y m * h (m*p) := by
  rw [table vp _ _ cut, sumLists]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  have pp := ((memBin vp).mp hp).1.pos
  have c : ∀ m, X < m → h (m*p) = 0 :=
    fun m b => cut _ (b.trans_le (Nat.le_mul_of_pos_right m pp))
  rw [table vp y (fun m => h (m*p)) c]
  exact sum_congr rfl fun t _ => by rw [List.prod_cons,Nat.mul_comm]

theorem sizes {p : ℕ} (vp : 0 < V) (cap : V ≤ log x)
    (near : log x ≤ (1+0.0000000001)*V)
    (lo : 4 ≤ j) (hi : j ≤ 14) (hp : p ∈ bin V j) :
    Nat.Prime p ∧ 0.0588*log x < log (p:ℝ) ∧ log (p:ℝ) < 0.221*log x := by
  obtain ⟨u,m⟩ := (memBin vp).mp hp
  have e := (Reverse.physicalIff vp (by exact_mod_cast u.pos : (0:ℝ) < p) j).mp m
  have l : (4:ℝ) ≤ j := by exact_mod_cast lo
  have t : (j:ℝ) ≤ 14 := by exact_mod_cast hi
  have a := (le_div_iff₀ vp).mp (le_trans (by linarith only [l] : (4:ℝ)/68 ≤ (j:ℝ)/68) e.1)
  have b := (div_lt_iff₀ vp).mp (lt_of_lt_of_le e.2 (by linarith only [t] : ((j:ℝ)+1)/68 ≤ (15:ℝ)/68))
  exact ⟨u,by linarith only [vp,near,a],by linarith only [vp,cap,b]⟩

#print axioms head
#print axioms rates
#print axioms table
#print axioms pair
#print axioms sizes
end Gap287.G41.Ordered
