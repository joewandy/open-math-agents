import G41RootResidual

/-! Collect compatible products by their union. Two occurrences of a
root impose the same condition. Different labels at one prime vanish. -/
noncomputable section
namespace Gap287.G41.Roots
open Finset
open scoped Classical
set_option maxHeartbeats 2400000

variable {k R : ℕ} {V : ℝ} {X : Finset Assignment} {A : Assignment}

def merge (u : Assignment × Assignment) : Assignment := u.1 ∪ u.2

def joins (X : Finset Assignment) :=
  ((X ×ˢ X).image merge).filter fun A : Assignment => Set.InjOn Prod.fst (↑A : Set (ℕ × ℕ))

def convolution (X : Finset Assignment) (c : Assignment → ℝ) (A : Assignment) :=
  ∑ u ∈ (X ×ˢ X).filter (fun u => merge u = A), c u.1 * c u.2

theorem joinSpec (h : A ∈ joins X) :
    Set.InjOn Prod.fst (↑A : Set (ℕ × ℕ)) ∧ ∃ L ∈ X, ∃ D ∈ X, A = L ∪ D := by
  obtain ⟨ms,inj⟩ := mem_filter.mp h
  obtain ⟨⟨L,D⟩,m,e⟩ := mem_image.mp ms
  exact ⟨inj,L,(mem_product.mp m).1,D,(mem_product.mp m).2,e.symm⟩

private lemma detect (A : Assignment) (f : ℕ → ℕ) :
    signal A f = if ∀ x ∈ A, x.2 = f x.1 then 1 else 0 := by
  split
  next h => exact prod_eq_one fun x hx => if_pos (h x hx)
  next h =>
    push Not at h
    obtain ⟨x,hx,ne⟩ := h
    exact prod_eq_zero hx (if_neg ne)

private lemma unionSignal (L D : Assignment) (f : ℕ → ℕ) :
    signal (L ∪ D) f = signal L f * signal D f := by
  have h : (∀ x ∈ L ∪ D, x.2 = f x.1) ↔
      (∀ x ∈ L, x.2 = f x.1) ∧ (∀ x ∈ D, x.2 = f x.1) :=
    ⟨fun r => ⟨fun x hx => r x (mem_union_left _ hx),fun x hx => r x (mem_union_right _ hx)⟩,
      fun r x hx => (mem_union.mp hx).elim (r.1 x) (r.2 x)⟩
  rw [detect,detect,detect]
  by_cases l : ∀ x ∈ L, x.2 = f x.1
  · rw [if_pos l,one_mul]
    exact if_congr (h.trans (and_iff_right l)) rfl rfl
  rw [if_neg l,zero_mul,if_neg (fun z => l (h.mp z).1)]

private lemma compatible (f : ℕ → ℕ) (nz : signal A f ≠ 0) :
    Set.InjOn Prod.fst (↑A : Set (ℕ × ℕ)) := by
  have r : ∀ x ∈ A, x.2 = f x.1 := by
    by_contra h
    exact nz ((detect A f).trans (if_neg h))
  intro x hx y hy e
  exact Prod.ext e ((r x hx).trans ((congrArg f e).trans (r y hy).symm))

private lemma squared (X : Finset Assignment) (c : Assignment → ℝ) (f : ℕ → ℕ) :
    (∑ A ∈ X, c A * signal A f)^2 =
      ∑ u ∈ X ×ˢ X, c u.1 * c u.2 * signal (merge u) f := by
  rw [sq,sum_product]
  simp only [sum_mul,mul_sum,merge,unionSignal]
  apply sum_congr rfl
  intro L _
  apply sum_congr rfl
  intro D _
  ring

theorem collect (X : Finset Assignment) (c : Assignment → ℝ) (f : ℕ → ℕ) :
    (∑ A ∈ X, c A * signal A f)^2 =
      ∑ A ∈ joins X, convolution X c A * signal A f := by
  let U := X ×ˢ X
  have maps : ∀ u ∈ U, merge u ∈ U.image merge := fun _ hu => mem_image_of_mem _ hu
  have keep : joins X ⊆ U.image merge := filter_subset _ _
  rw [squared,← sum_fiberwise_of_maps_to maps]
  refine Eq.trans ?_ (sum_subset keep ?_).symm
  · apply sum_congr rfl
    intro A _
    rw [convolution,sum_mul]
    apply sum_congr rfl
    intro u hu
    rw [(mem_filter.mp hu).2]
  intro A h out
  have z : signal A f = 0 := by
    by_contra nz
    exact out (mem_filter.mpr ⟨h,compatible f nz⟩)
  rw [z,mul_zero]

private lemma countPairs (X : Finset Assignment) (A : Assignment) :
    (((X ×ˢ X).filter (fun u => merge u = A)).card:ℝ) ≤ ((2:ℝ)^A.card)^2 := by
  have incl : (X ×ˢ X).filter (fun u => merge u = A) ⊆ A.powerset ×ˢ A.powerset := by
    intro u hu
    rw [← (mem_filter.mp hu).2]
    exact mem_product.mpr ⟨mem_powerset.mpr subset_union_left,mem_powerset.mpr subset_union_right⟩
  have h := card_le_card incl
  rw [card_product,card_powerset,← sq] at h
  exact_mod_cast h

theorem magnitude (vp : 0 < V) (el : 19 < Real.log (k:ℝ)) (R : ℕ) (E : Finset ℕ)
    (X : Finset Assignment) (A : Assignment) :
    |convolution X (coeff k V R E) A| ≤ ((2:ℝ)^A.card)^2*(1+V)^(2*k) := by
  let U := (X ×ˢ X).filter (fun u => merge u = A)
  have each (u : Assignment × Assignment) (_ : u ∈ U) :
      |coeff k V R E u.1 * coeff k V R E u.2| ≤ (1+V)^(2*k) := by
    rw [abs_mul,Nat.mul_comm 2 k,pow_mul,sq]
    exact mul_le_mul (coeffBound vp el _ _ _) (coeffBound vp el _ _ _) (abs_nonneg _)
      (by positivity)
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum each).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (countPairs X A) (by positivity)

theorem rawSquare (k : ℕ) (V : ℝ) (R : ℕ) (E : Finset ℕ) (f : ℕ → ℕ) :
    (raw k V R E f)^2 = ∑ A ∈ joins (family k V R E),
      convolution (family k V R E) (coeff k V R E) A * signal A f := by
  rw [linear,collect]

#print axioms joinSpec
#print axioms collect
#print axioms magnitude
#print axioms rawSquare
end Gap287.G41.Roots
