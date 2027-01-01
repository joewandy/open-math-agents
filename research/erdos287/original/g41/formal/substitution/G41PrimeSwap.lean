import G41PrimeLists

/-! Isolate the first prime with the other coordinates fixed, then
interchange its continuum measure with the finite count of those coordinates. -/
noncomputable section
namespace Gap287.G41.Substitution
open Finset Real Reverse MeasureTheory
open scoped ENNReal Classical
set_option maxHeartbeats 3000000

variable {V : ℝ}

theorem sumLists {R : Type*} [AddCommMonoid R] (V : ℝ) (a : ℕ) (x : List ℕ)
    (f : List ℕ → R) :
    ∑ y ∈ lists V (a::x), f y = ∑ p ∈ bin V a, ∑ y ∈ lists V x, f (p::y) := by
  have inj : Function.Injective (fun z : ℕ × List ℕ => z.1::z.2) := by
    intro s t e
    exact Prod.ext (List.cons.inj e).1 (List.cons.inj e).2
  rw [lists,sum_image inj.injOn,sum_product]

private lemma count {α : Type*} (S : Finset α) (P : α → Prop) [DecidablePred P] :
    ((S.filter P).card : ℝ≥0∞) = ∑ i ∈ S, if P i then (1 : ℝ≥0∞) else 0 := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]

/-- Group the ordered tuples by the full labelled tail y. -/
theorem splitHead (vp : 0 < V) (a : ℕ) (x : List ℕ) (l r : ℝ) :
    ((hits V (a::x) l r).card : ℝ≥0∞) =
      ∑ y ∈ lists V x,
        (((bin V a).filter fun p : ℕ => (p:ℝ) ∈ Set.Ioc (l/y.prod) (r/y.prod)).card : ℝ≥0∞) := by
  rw [hits,count,sumLists,sum_comm]
  apply sum_congr rfl
  intro y hy
  have yp : 0 < (y.prod:ℝ) := by exact_mod_cast prodPositive vp hy
  rw [count]
  apply sum_congr rfl
  intro p _
  simp only [List.prod_cons,Nat.cast_mul,Set.mem_Ioc,div_lt_iff₀ yp,le_div_iff₀ yp]

theorem measurableBin (vp : 0 < V) (a : ℕ) : MeasurableSet (physicalBin V a) := by
  rw [physicalInterval vp]
  exact measurableSet_Ico

theorem positiveBin {p : ℝ} {a : ℕ} (hp : p ∈ physicalBin V a) : 0 < p := by
  obtain ⟨u,_,rfl⟩ := hp
  exact exp_pos _

private lemma swapIndicators (vp : 0 < V) (a : ℕ) (l r : ℝ) :
    productMass V [a] l r = ∫⁻ p in physicalBin V a,
      (Set.Ioc l r).indicator (fun p => ENNReal.ofReal (1/log p)) p := by
  rw [productMass,← lintegral_indicator measurableSet_Ioc,
    ← lintegral_indicator (measurableBin vp a),Set.indicator_indicator,
    Set.indicator_indicator,Set.inter_comm]

/-- In the mixed integral the remaining product interval is still (l/p,r/p].
The open left endpoint matters for the terms counted by the discrete sum. -/
theorem swapHead (vp : 0 < V) (a : ℕ) (x : List ℕ) (l r : ℝ) :
    ∑ y ∈ lists V x, productMass V [a] (l/y.prod) (r/y.prod) =
      ∫⁻ p in physicalBin V a, ENNReal.ofReal (1/log p) *
        ((hits V x (l/p) (r/p)).card : ℝ≥0∞) := by
  let f := fun (y : List ℕ) =>
    (Set.Ioc (l/(y.prod:ℝ)) (r/(y.prod:ℝ))).indicator (fun p => ENNReal.ofReal (1/log p))
  have m (y : List ℕ) : Measurable (f y) := by
    unfold f
    exact Measurable.indicator (by fun_prop) measurableSet_Ioc
  simp_rw [swapIndicators vp]
  rw [← lintegral_finsetSum (lists V x) (f := f) (fun y _ => m y)]
  apply setLIntegral_congr_fun (measurableBin vp a)
  intro p hp
  have pp := positiveBin hp
  dsimp only
  rw [hits,count,mul_sum]
  apply sum_congr rfl
  intro y hy
  have yp : 0 < (y.prod:ℝ) := by exact_mod_cast prodPositive vp hy
  have e : p ∈ Set.Ioc (l/(y.prod:ℝ)) (r/(y.prod:ℝ)) ↔
      (y.prod:ℝ) ∈ Set.Ioc (l/p) (r/p) := by
    rw [Set.mem_Ioc,Set.mem_Ioc,div_lt_iff₀ yp,le_div_iff₀ yp,
      div_lt_iff₀ pp,le_div_iff₀ pp,mul_comm p]
  unfold f
  by_cases b : p ∈ Set.Ioc (l/(y.prod:ℝ)) (r/(y.prod:ℝ))
  · rw [Set.indicator_of_mem b,if_pos (e.mp b),mul_one]
  rw [Set.indicator_of_notMem b,if_neg (mt e.mpr b),mul_zero]

#print axioms sumLists
#print axioms splitHead
#print axioms measurableBin
#print axioms positiveBin
#print axioms swapHead
end Gap287.G41.Substitution
