import G41RootDefs
import G41TiltLocal
import G41RowBudget

/-! Each row has a graph of prime owners. Expanding over subsets of that
graph keeps the label, even when different rows use different owners. -/
noncomputable section
namespace Gap287.G41.Roots
open Finset Rounding Gap287.G41.Polynomial
open scoped Classical
set_option maxHeartbeats 2400000

variable {k R p : ℕ} {V : ℝ} {m : Fin k → ℕ} {E : Finset ℕ} {A : Assignment}

def tag (m : Fin k → ℕ) (p : ℕ) : ℕ × ℕ :=
  (p,((owner m p).map Fin.val).getD k)

def graph (m : Fin k → ℕ) : Assignment := (support m).image (tag m)

def live (m : Fin k → ℕ) (E : Finset ℕ) := (graph m).filter fun x => x.2 ∉ E

def family (k : ℕ) (V : ℝ) (R : ℕ) (E : Finset ℕ) :=
  (rows k V R none).biUnion fun m => (live m E).powerset

def signal (A : Assignment) (f : ℕ → ℕ) : ℝ :=
  ∏ x ∈ A, if x.2 = f x.1 then (1:ℝ) else 0

def termAt (E : Finset ℕ) (m : Fin k → ℕ) (f : ℕ → ℕ) :=
  ∏ p ∈ support m, Tilt.atRoot E p (f p) (owner m p)

def raw (k : ℕ) (V : ℝ) (R : ℕ) (E : Finset ℕ) (f : ℕ → ℕ) :=
  ∑ m ∈ rows k V R none, rowWeight V none m * termAt E m f

def piece (V : ℝ) (m : Fin k → ℕ) (A : Assignment) : ℝ :=
  rowWeight V none m * (-1)^A.card * ∏ x ∈ graph m \ A, 1/(x.1:ℝ)

def coeff (k : ℕ) (V : ℝ) (R : ℕ) (E : Finset ℕ) (A : Assignment) :=
  ∑ m ∈ (rows k V R none).filter (fun m => A ⊆ live m E), piece V m A

theorem tagInj (m : Fin k → ℕ) : Function.Injective (tag m) :=
  fun _ _ e => congrArg Prod.fst e

theorem onSupport (sq : Squarefree (∏ i, m i)) (hp : p ∈ support m) :
    ∃ i : Fin k, owner m p = some i ∧ tag m p = (p,i.val) := by
  obtain ⟨pp,i,d⟩ := (mem_support sq).mp hp
  have e := (owner_iff sq pp).mpr d
  exact ⟨i,e,by simp [tag,e]⟩

theorem inRange (sq : Squarefree (∏ i, m i)) {x : ℕ × ℕ} (hx : x ∈ graph m) :
    x.1 ∈ support m ∧ x.2 ∈ range k := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨i,_,e⟩ := onSupport sq hp
  rw [e]
  exact ⟨hp,mem_range.mpr i.isLt⟩

theorem atSome (E : Finset ℕ) (p q : ℕ) (i : Fin k) :
    Tilt.atRoot E p q (some i) =
      1/(p:ℝ) - if i.val ∉ E ∧ i.val = q then 1 else 0 := by
  by_cases h : i.val ∈ E
  · simp only [Tilt.atRoot,Local.factor,Local.active,h,if_true,not_true_eq_false,
      false_and,if_false,reduceCtorEq]
    rfl
  simp only [Tilt.atRoot,Local.factor,Local.active,h,if_false,not_false_eq_true,
    true_and,reduceCtorEq]
  rfl

theorem atNone (k : ℕ) (E : Finset ℕ) (p q : ℕ) :
    Tilt.atRoot E p q (none : Option (Fin k)) = 1 := by
  change (1:ℝ) - 0 = 1
  exact sub_zero _

private def chooseRoot (E : Finset ℕ) (f : ℕ → ℕ) (x : ℕ × ℕ) : ℝ :=
  if x.2 ∉ E ∧ x.2 = f x.1 then 1 else 0

private lemma asGraph (sq : Squarefree (∏ i, m i)) (E : Finset ℕ) (f : ℕ → ℕ) :
    termAt E m f = ∏ x ∈ graph m, (-chooseRoot E f x + 1/(x.1:ℝ)) := by
  rw [termAt,graph,prod_image (tagInj m).injOn]
  apply prod_congr rfl
  intro p hp
  obtain ⟨i,o,t⟩ := onSupport sq hp
  rw [o,t,atSome,sub_eq_neg_add]
  rfl

private lemma chosen (ha : A ⊆ graph m) (E : Finset ℕ) (f : ℕ → ℕ) :
    (∏ x ∈ A, -chooseRoot E f x) =
    if A ⊆ live m E then (-1)^A.card * signal A f else 0 := by
  by_cases sub : A ⊆ live m E
  · rw [if_pos sub,signal,← prod_const,← prod_mul_distrib]
    apply prod_congr rfl
    intro x hx
    simp only [chooseRoot,(mem_filter.mp (sub hx)).2,not_false_eq_true,true_and,neg_one_mul]
  rw [if_neg sub]
  obtain ⟨x,hx,out⟩ := not_subset.mp sub
  have e : x.2 ∈ E := by
    by_contra h
    exact out (mem_filter.mpr ⟨ha hx,h⟩)
  exact prod_eq_zero hx (by simp [chooseRoot,e])

private lemma oneRow (sq : Squarefree (∏ i, m i)) (V : ℝ) (E : Finset ℕ) (f : ℕ → ℕ) :
    rowWeight V none m * termAt E m f =
      ∑ A ∈ (live m E).powerset, piece V m A * signal A f := by
  have same : (graph m).powerset.filter (fun A => A ⊆ live m E) = (live m E).powerset := by
    ext A
    simp only [mem_filter,mem_powerset]
    exact ⟨And.right,fun z => ⟨z.trans (filter_subset _ _),z⟩⟩
  rw [asGraph sq,prod_add,mul_sum,← same,sum_filter]
  apply sum_congr rfl
  intro A hA
  rw [chosen (mem_powerset.mp hA)]
  split
  · unfold piece
    ring
  rw [zero_mul,mul_zero]

theorem linear (k : ℕ) (V : ℝ) (R : ℕ) (E : Finset ℕ) (f : ℕ → ℕ) :
    raw k V R E f = ∑ A ∈ family k V R E, coeff k V R E A * signal A f := by
  unfold raw coeff
  simp_rw [sum_mul,sum_filter]
  rw [sum_comm (s := family k V R E)]
  apply sum_congr rfl
  intro m hm
  have same : (family k V R E).filter (fun A => A ⊆ live m E) = (live m E).powerset := by
    ext A
    rw [mem_filter,mem_powerset]
    exact ⟨And.right,fun z => ⟨mem_biUnion.mpr ⟨m,hm,mem_powerset.mpr z⟩,z⟩⟩
  rw [← sum_filter,same]
  exact oneRow (rowSquarefree hm) V E f

#print axioms tagInj
#print axioms onSupport
#print axioms inRange
#print axioms atSome
#print axioms atNone
#print axioms linear
end Gap287.G41.Roots
