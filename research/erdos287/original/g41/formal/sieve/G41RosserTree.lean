import G41Rosser

/-! Exact first-failure recurrence, valid both for indicators and for
independent probabilities on the same prime set. -/
noncomputable section
namespace Gap287.G41.Rosser
open Finset Real
set_option maxHeartbeats 1800000

variable {P Q : Finset ℕ} {p q : ℕ} {g : ℕ → ℝ} {D z : ℝ} {up : Bool}

def UnitWeights (P : Finset ℕ) (g : ℕ → ℝ) := ∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 1

def deviation (P : Finset ℕ) (up : Bool) (D : ℝ) (g : ℕ → ℝ) :=
  if up then weight P up D g - survival P g else survival P g - weight P up D g

theorem lgPositive (pp : p.Prime) : 0 < lg p :=
  log_pos (by exact_mod_cast pp.one_lt)

theorem lgOrder (pp : p.Prime) (pq : p < q) : lg p < lg q :=
  log_lt_log (Nat.cast_pos.mpr pp.pos) (Nat.cast_lt.mpr pq)

theorem lgIff (pp : p.Prime) (qq : q.Prime) : lg p < lg q ↔ p < q :=
  ⟨fun e => by
    by_contra! d
    exact e.not_ge (log_le_log (Nat.cast_pos.mpr qq.pos) (Nat.cast_le.mpr d)),lgOrder pp⟩

theorem telescope (P : Finset ℕ) (g : ℕ → ℝ) :
    (∑ p ∈ P, g p * survival (below P p) g) = 1 - survival P g := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    rcases P.eq_empty_or_nonempty with e|h
    · simp [e,survival]
    let m := P.max' h
    have hm : m ∈ P := max'_mem _ _
    let R := P.erase m
    have rest := ih R (erase_ssubset hm)
    have eq : below P m = R := by
      ext i
      rw [below,mem_filter,mem_erase]
      exact ⟨fun hi => ⟨hi.2.ne,hi.1⟩,fun hi => ⟨hi.2,
        lt_of_le_of_ne (le_max' _ i hi.2) hi.1⟩⟩
    have unchanged (i : ℕ) (hi : i ∈ R) : below P i = below R i := by
      have le : i ≤ m := le_max' _ i (mem_erase.mp hi).2
      ext j
      simp only [R,below,mem_filter,mem_erase]
      exact ⟨fun hj => ⟨⟨(hj.2.trans_le le).ne,hj.1⟩,hj.2⟩,fun hj => ⟨hj.1.2,hj.2⟩⟩
    have surv : survival P g = (1-g m)*survival R g := by
      exact (mul_prod_erase P (fun p => 1-g p) hm).symm
    rw [← add_sum_erase _ _ hm,eq,surv]
    have r : (∑ i ∈ R, g i * survival (below P i) g) = 1 - survival R g :=
      Eq.trans (sum_congr rfl fun i hi => by rw [unchanged i hi]) rest
    rw [r]
    ring

theorem survivalNonneg (w : UnitWeights P g) : 0 ≤ survival P g :=
  prod_nonneg fun _ hp => sub_nonneg.mpr (w _ hp).2

theorem monoSurvival (w : UnitWeights P g) (sub : Q ⊆ P) :
    survival P g ≤ survival Q g := by
  have step := prod_le_one (f := fun p => 1-g p) (s := P \ Q)
    (fun _ h => sub_nonneg.mpr (w _ (mem_sdiff.mp h).1).2)
    (fun _ h => sub_le_self _ (w _ (mem_sdiff.mp h).1).1)
  have pos := survivalNonneg (P := Q) (fun _ h => w _ (sub h))
  unfold survival
  rw [← prod_sdiff sub]
  exact mul_le_of_le_one_left pos step

theorem frontBelow (pr : Primes P) (h : p ∈ front P up D) :
    below (front P up D) p = below P p := by
  ext q
  rw [below,below,front,mem_filter,mem_filter,mem_filter]
  refine ⟨fun z => ⟨z.1.1,z.2⟩,fun z => ⟨⟨z.1,?_⟩,z.2⟩⟩
  exact (mem_filter.mp h).2.imp_right (fun t => by linarith only [t,lgOrder (pr q z.1) z.2])

theorem recursion (pr : Primes P) (up : Bool) (D : ℝ) (g : ℕ → ℝ) :
    deviation P up D g =
      survival (front P up D) g - survival P g +
        ∑ p ∈ front P up D, g p * deviation (below P p) (!up) (D-lg p) g := by
  have first : (∑ p ∈ front P up D, g p * survival (below P p) g) =
      1 - survival (front P up D) g := by
    exact Eq.trans (sum_congr rfl fun p hp => by rw [frontBelow pr hp])
      (telescope _ _)
  have yes : front P false D = P := by simp [front]
  cases up
  · rw [yes] at first ⊢
    simp only [deviation,Bool.false_eq_true,if_false,Bool.not_false,if_true]
    rw [descend,yes]
    simp only [mul_sub,sum_sub_distrib,first,Bool.not_false]
    ring
  simp only [deviation,if_true,Bool.not_true,Bool.false_eq_true,if_false]
  rw [descend]
  simp only [mul_sub,sum_sub_distrib,first,Bool.not_true]
  ring

theorem pointwise (pr : Primes P) (w : UnitWeights P g) (up : Bool) (D : ℝ) :
    0 ≤ deviation P up D g := by
  induction P using Finset.strongInductionOn generalizing up D with
  | _ P ih =>
    rw [recursion pr]
    refine add_nonneg (sub_nonneg.mpr (monoSurvival w (filter_subset ..))) (sum_nonneg ?_)
    intro p hp
    have mem := (mem_filter.mp hp).1
    have sub : below P p ⊆ P := filter_subset ..
    have ss : below P p ⊂ P := ⟨sub,fun h => (lt_irrefl p) (mem_filter.mp (h mem)).2⟩
    exact mul_nonneg (w p mem).1 (ih _ ss (fun q h => pr _ (sub h)) (fun q h => w _ (sub h)) _ _)

theorem sandwich (pr : Primes P) (w : UnitWeights P g) (D : ℝ) :
    weight P false D g ≤ survival P g ∧ survival P g ≤ weight P true D g := by
  exact ⟨sub_nonneg.mp (pointwise pr w false D),sub_nonneg.mp (pointwise pr w true D)⟩

#print axioms lgPositive
#print axioms lgOrder
#print axioms lgIff
#print axioms telescope
#print axioms survivalNonneg
#print axioms monoSurvival
#print axioms frontBelow
#print axioms recursion
#print axioms pointwise
#print axioms sandwich
end Gap287.G41.Rosser
