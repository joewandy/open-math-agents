import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Finite expansions on a prescribed set of products. The family of
pieces may be empty, and different expansions may have unrelated finite
index types. The cost is the sum of the absolute outer coefficients. -/
noncomputable section
namespace Gap287.G41.HB.Blend
open Finset
open scoped Classical
set_option maxHeartbeats 2200000

universe u v w

def Span {P : Type u} (good : P → Prop) (f : P → ℕ → ℕ → ℂ)
    (matchOn : ℕ → ℕ → Prop) (K : ℕ → ℂ) (C : ℝ) : Prop :=
  ∃ (κ : Type) (T : Finset κ) (z : κ → ℂ) (piece : κ → P),
    (∑ i ∈ T, ‖z i‖) ≤ C ∧ (∀ i ∈ T, good (piece i)) ∧
    ∀ m n, matchOn m n → K (m*n) = ∑ i ∈ T, z i*f (piece i) m n

namespace Span
variable {P : Type u} {Q : Type v} {I : Type w}
    {good : P → Prop} {f : P → ℕ → ℕ → ℂ}
    {matchOn narrower : ℕ → ℕ → Prop} {K L : ℕ → ℂ} {C D : ℝ}

theorem zero : Span good f matchOn (fun _ => 0) 0 := by
  refine ⟨Fin 0,∅,fun _ => 0,Fin.elim0,?_⟩
  simp

theorem single {p : P} (h : good p)
    (eq : ∀ m n, matchOn m n → K (m*n) = f p m n) :
    Span good f matchOn K 1 := by
  refine ⟨Unit,{()},fun _ => 1,fun _ => p,?_⟩
  simpa using And.intro h eq

theorem nonneg (s : Span good f matchOn K C) : 0 ≤ C := by
  obtain ⟨_,_,_,_,a,_,_⟩ := s
  exact (sum_nonneg fun _ _ => norm_nonneg _).trans a

theorem mono (s : Span good f matchOn K C) (le : C ≤ D) : Span good f matchOn K D := by
  obtain ⟨κ,T,z,p,a,h,e⟩ := s
  exact ⟨κ,T,z,p,a.trans le,h,e⟩

theorem congr (s : Span good f matchOn K C)
    (eq : ∀ m n, matchOn m n → L (m*n) = K (m*n)) : Span good f matchOn L C := by
  obtain ⟨κ,T,z,p,a,h,e⟩ := s
  exact ⟨κ,T,z,p,a,h,fun m n h₀ => (eq m n h₀).trans (e m n h₀)⟩

theorem restrict (s : Span good f matchOn K C) (sub : ∀ m n, narrower m n → matchOn m n) :
    Span good f narrower K C := by
  obtain ⟨κ,T,z,p,a,h,e⟩ := s
  exact ⟨κ,T,z,p,a,h,fun m n h₀ => e m n (sub m n h₀)⟩

theorem repack {valid : Q → Prop} {g : Q → ℕ → ℕ → ℂ}
    (s : Span good f matchOn K C) (r : P → Q)
    (ok : ∀ p, good p → valid (r p))
    (eq : ∀ p, good p → ∀ m n, matchOn m n → f p m n = g (r p) m n) :
    Span valid g matchOn K C := by
  obtain ⟨κ,T,z,p,a,h,e⟩ := s
  refine ⟨κ,T,z,fun i => r (p i),a,fun _ hi => ok _ (h _ hi),?_⟩
  intro m n h₀
  rw [e m n h₀]
  exact sum_congr rfl fun i hi => congrArg (z i * ·) (eq _ (h _ hi) m n h₀)

theorem scale (s : Span good f matchOn K C) (c : ℂ) :
    Span good f matchOn (fun k => c*K k) (‖c‖*C) := by
  obtain ⟨κ,T,z,p,a,h,e⟩ := s
  refine ⟨κ,T,fun i => c*z i,p,?_,h,?_⟩
  · simp only [norm_mul,← mul_sum]
    exact mul_le_mul_of_nonneg_left a (norm_nonneg _)
  intro m n h₀
  change c*K (m*n) = _
  rw [e m n h₀,mul_sum]
  exact sum_congr rfl fun i _ => (mul_assoc _ _ _).symm

theorem add (s : Span good f matchOn K C) (t : Span good f matchOn L D) :
    Span good f matchOn (fun k => K k+L k) (C+D) := by
  obtain ⟨κ,T,z,p,a,h,e⟩ := s
  obtain ⟨ι,U,y,q,b,g,l⟩ := t
  refine ⟨κ ⊕ ι,T.disjSum U,Sum.elim z y,Sum.elim p q,?_,?_,?_⟩
  · rw [sum_disjSum]
    exact add_le_add a b
  · rintro (i|j) h₀
    · exact h _ (inl_mem_disjSum.mp h₀)
    exact g _ (inr_mem_disjSum.mp h₀)
  intro m n h₀
  rw [sum_disjSum]
  exact congrArg₂ (· + ·) (e m n h₀) (l m n h₀)

theorem sum (S : Finset I) {A : I → ℕ → ℂ} {c : I → ℝ}
    (h : ∀ i ∈ S, Span good f matchOn (A i) (c i)) :
    Span good f matchOn (fun k => ∑ i ∈ S, A i k) (∑ i ∈ S, c i) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact zero
  | @insert i T hi ih =>
    simp only [sum_insert hi]
    exact (h _ (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem sumBound (S : Finset I) {A : I → ℕ → ℂ}
    (h : ∀ i ∈ S, Span good f matchOn (A i) C) :
    Span good f matchOn (fun k => ∑ i ∈ S, A i k) (S.card*C) := by
  simpa only [sum_const,nsmul_eq_mul] using sum S (c:=fun _ => C) h

theorem weighted (S : Finset I) (z : I → ℂ) {A : I → ℕ → ℂ} {c : I → ℝ}
    (h : ∀ i ∈ S, Span good f matchOn (A i) (c i)) :
    Span good f matchOn (fun k => ∑ i ∈ S, z i*A i k) (∑ i ∈ S, ‖z i‖*c i) :=
  sum S (A:=fun i k => z i*A i k) fun i hi => (h _ hi).scale (z i)

theorem weightedBound (S : Finset I) (z : I → ℂ) {A : I → ℕ → ℂ}
    (h : ∀ i ∈ S, Span good f matchOn (A i) C)
    (mass : (∑ i ∈ S, ‖z i‖) ≤ D) (cp : 0 ≤ C) :
    Span good f matchOn (fun k => ∑ i ∈ S, z i*A i k) (D*C) := by
  apply (weighted S z (c:=fun _ => C) h).mono
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right mass cp

#print axioms zero
#print axioms single
#print axioms nonneg
#print axioms mono
#print axioms congr
#print axioms restrict
#print axioms repack
#print axioms scale
#print axioms add
#print axioms sum
#print axioms sumBound
#print axioms weighted
#print axioms weightedBound
end Span
end Gap287.G41.HB.Blend
end
