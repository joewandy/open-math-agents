import OuterSpectrum

/-!
Two sufficiently large sets of reachable residues and one product of
fair Bernoulli factors with large energy yield every target. This proof
needs no uniformity of the subset sums inside a bank.
-/

noncomputable section
namespace Gap287.G23.Outer

open Finset Real Rect OddSupport
open scoped Classical

variable {ι : Type*} {p : ℕ} [NeZero p]
    {S T : Finset (ZMod p)} {R : Finset ι} {f : ι → ZMod p} {Z : ℝ}

def combined (S T : Finset (ZMod p)) (R : Finset ι) (f : ι → ZMod p) (t h : ZMod p) :=
  wave S h * wave T h * mode R f t h

theorem combined_expand (S T : Finset (ZMod p)) (R : Finset ι) (f : ι → ZMod p)
    (t h : ZMod p) :
    combined S T R f t h = ∑ s ∈ S, ∑ w ∈ T, mode R f (t-s-w) h := by
  rw [combined,wave,wave,sum_mul,sum_mul]
  refine sum_congr rfl fun s _ => ?_
  rw [mul_sum,sum_mul]
  refine sum_congr rfl fun w _ => ?_
  rw [mode,mode,← mul_assoc,← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul]
  congr 2
  ring

theorem combined_zero (S T : Finset (ZMod p)) (R : Finset ι) (f : ι → ZMod p)
    (t : ZMod p) : combined S T R f t 0 = (#S:ℂ)*#T := by
  rw [combined,wave_zero,wave_zero,mode_zero,mul_one]

theorem miss_zero {t : ZMod p} (miss : ∀ s ∈ S, ∀ w ∈ T, t-s-w ∉ reach R f) :
    (∑ h : ZMod p, combined S T R f t h) = 0 := by
  simp_rw [combined_expand]
  rw [sum_comm]
  refine sum_eq_zero fun s hs => ?_
  rw [sum_comm]
  refine sum_eq_zero fun w hw => ?_
  have dead : witnesses R f (t-s-w) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro U hU
    obtain ⟨sub,eq⟩ := mem_filter.mp hU
    exact miss s hs w hw (mem_reach.mpr ⟨U,mem_powerset.mp sub,eq⟩)
  rw [inversion,dead,card_empty,Nat.cast_zero,mul_zero,zero_div]

theorem damped (pos : 0 < Z) (sp : 0 < #S) (tp : 0 < #T)
    (lo : (p:ℝ) ≤ exp Z * #S) (hi : (p:ℝ) ≤ exp Z * #T)
    (energy : ∀ h, h ≠ 0 → Z ≤ phaseEnergy R f h) (t : ZMod p) :
    ‖∑ h ∈ univ.erase 0, combined S T R f t h‖ < (#S:ℝ)*#T := by
  have point (h) (hh : h ∈ univ.erase 0) :
      ‖combined S T R f t h‖ ≤ ‖wave S h‖*‖wave T h‖*exp (-2*Z) := by
    rw [combined,norm_mul,norm_mul]
    refine mul_le_mul_of_nonneg_left ((mode_bound R f t h).trans (exp_le_exp.mpr ?_))
      (by positivity)
    linarith only [energy h (mem_erase.mp hh).1]
  refine lt_of_le_of_lt ((norm_sum_le _ _).trans (sum_le_sum point)) ?_
  rw [← sum_mul]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (wave_pair _ lo hi) (exp_pos _).le) ?_
  rw [show exp Z * (#S:ℝ) * #T * exp (-2*Z) = exp (Z + -2*Z)*((#S:ℝ)*#T) by rw [exp_add]; ring]
  exact mul_lt_of_lt_one_left (by positivity) (exp_lt_one_iff.mpr (by linarith))

theorem triple {A B : Finset ι} (pos : 0 < Z)
    (lo : (p:ℝ) ≤ exp Z * #(reach A f)) (hi : (p:ℝ) ≤ exp Z * #(reach B f))
    (energy : ∀ h, h ≠ 0 → Z ≤ phaseEnergy R f h) (t : ZMod p) :
    ∃ s ∈ reach A f, ∃ w ∈ reach B f, t-s-w ∈ reach R f := by
  by_contra! miss
  have small := damped pos (reach_pos A f) (reach_pos B f) lo hi energy t
  rw [sum_erase_eq_sub (mem_univ _),miss_zero miss,combined_zero,zero_sub,norm_neg,
    norm_mul,Complex.norm_natCast,Complex.norm_natCast] at small
  exact lt_irrefl _ small

variable [DecidableEq ι]

theorem combined_cover {A B : Finset ι} (ab : Disjoint A B) (ar : Disjoint (A ∪ B) R)
    (pos : 0 < Z) (lo : (p:ℝ) ≤ exp Z * #(reach A f)) (hi : (p:ℝ) ≤ exp Z * #(reach B f))
    (energy : ∀ h, h ≠ 0 → Z ≤ phaseEnergy R f h) (t : ZMod p) :
    ∃ U ⊆ A ∪ B ∪ R, ∑ i ∈ U, f i = t := by
  obtain ⟨s,ss,w,ww,rr⟩ := triple pos lo hi energy t
  obtain ⟨V,va,ve⟩ := mem_reach.mp ss
  obtain ⟨W,wb,we⟩ := mem_reach.mp ww
  obtain ⟨X,xr,xe⟩ := mem_reach.mp rr
  have inc := union_subset_union va wb
  refine ⟨V ∪ W ∪ X,union_subset_union inc xr,?_⟩
  rw [sum_union (ar.mono inc xr),sum_union (ab.mono va wb),ve,we,xe]
  ring

#print axioms combined_expand
#print axioms combined_zero
#print axioms miss_zero
#print axioms damped
#print axioms triple
#print axioms combined_cover
end Gap287.G23.Outer
end
