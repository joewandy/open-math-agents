import G41RootSquare
import G41PairRound

/-! The extended wheel removes every prime below the cutoff and the
reserved prime. Two short rows pay their actual product caps. -/
noncomputable section
namespace Gap287.G41.Roots
open Finset Real Rounding Gap287.G41.Polynomial
open scoped Classical
set_option maxHeartbeats 2400000

variable {k R v M i j : ℕ} {V : ℝ} {b : Forms} {m : Fin k → ℕ}
variable {E P : Finset ℕ} {A : Assignment} {a : Main.Data}

theorem shortSupport (s : Setup.Genuine b v) (vp : 0 < V) (e : R = b.W.lcm v)
    {m : Fin b.k → ℕ} (hm : m ∈ rows b.k V R none) :
    support m ⊆ Rosser.short (Setup.Z b.k) v V := by
  intro p hp
  obtain ⟨pp,i,d⟩ := (mem_support (rowSquarefree hm)).mp hp
  have absent : ¬ p ∣ b.W.lcm v := by
    rw [← e]
    intro bad
    apply pp.not_dvd_one
    rw [← (rowCoprime hm).gcd_eq_one]
    exact Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) bad
  have z : Setup.Z b.k < p := by
    by_contra! low
    have le : (p:ℝ) ≤ Setup.bound b.k :=
      (Nat.cast_le.mpr low).trans (Nat.floor_le (by unfold Setup.bound; positivity))
    exact absent ((s.primes pp).2.mpr (.inl le))
  have nv : p ≠ v := fun eq => absent ((s.primes pp).2.mpr (.inr eq))
  have om : m i ∈ ordinary V := by simpa using rowAt hm i
  obtain ⟨pos,up⟩ := ordinaryBound om
  have low := log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast pp.pos)
  have le := log_le_log (Nat.cast_pos.mpr pp.pos) (Nat.cast_le.mpr (Nat.le_of_dvd pos d))
  refine Rosser.blockSpec.mpr ⟨pp,z,nv,low,?_⟩
  unfold Rosser.lg Rosser.small
  unfold Rate.cut at up
  linarith only [vp,up,le]

theorem rough (b : Forms) (v : ℕ) (V : ℝ) :
    ∀ p ∈ Rosser.short (Setup.Z b.k) v V, b.k < p := by
  intro p hp
  have kp : 1 ≤ b.k := le_trans (by decide) b.kLower
  apply lt_of_le_of_lt _ (Rosser.blockSpec.mp hp).2.1
  apply le_trans _ (Setup.belowZ b.size)
  simpa using Nat.pow_le_pow_right kp (show 1 ≤ 902*b.k by omega)

private lemma halfProduct (hm : m ∈ rows k V R none) (sub : A ⊆ graph m) :
    ((∏ x ∈ A, x.1 : ℕ):ℝ) ≤ exp (0.0125*V) := by
  have le : (∏ x ∈ A, x.1) ≤ ∏ x ∈ graph m, x.1 :=
    prod_le_prod_of_subset_of_one_le sub (fun _ _ => Nat.zero_le _)
      (fun _ hx _ => (Nat.prime_of_mem_primeFactors (inRange (rowSquarefree hm) hx).1).pos)
  have e : (∏ x ∈ graph m, x.1) = ∏ i, m i := by
    rw [graph,prod_image (tagInj m).injOn]
    exact Nat.prod_primeFactors_of_squarefree (rowSquarefree hm)
  rw [e] at le
  apply (Nat.cast_le.mpr le).trans
  simpa only [reduceCtorEq,if_false] using rowCut hm

private lemma familySpec (sub : ∀ m ∈ rows k V R none, support m ⊆ P)
    (h : A ∈ family k V R E) :
    (∀ x ∈ A, x.1 ∈ P ∧ x.2 ∈ range k \ E) ∧
    ((∏ x ∈ A, x.1 : ℕ):ℝ) ≤ exp (0.0125*V) := by
  obtain ⟨m,hm,ha⟩ := mem_biUnion.mp h
  have selected := mem_powerset.mp ha
  have incl : A ⊆ graph m := selected.trans (filter_subset _ _)
  refine ⟨?_,halfProduct hm incl⟩
  intro x hx
  obtain ⟨pr,l⟩ := inRange (rowSquarefree hm) (incl hx)
  exact ⟨sub m hm pr,mem_sdiff.mpr ⟨l,(mem_filter.mp (selected hx)).2⟩⟩

theorem joinedValid (sub : ∀ m ∈ rows a.b.k a.v a.R none,
    support m ⊆ Rosser.short (Setup.Z a.b.k) v a.v)
    (h : A ∈ joins (family a.b.k a.v a.R {i,j})) : Valid a v i j A := by
  obtain ⟨inj,L,hl,D,hd,rfl⟩ := joinSpec h
  obtain ⟨left,l⟩ := familySpec sub hl
  obtain ⟨right,d⟩ := familySpec sub hd
  refine ⟨inj,fun x hx => (mem_union.mp hx).elim (left x) (right x),?_⟩
  have pos : 1 ≤ ∏ x ∈ L ∩ D, x.1 :=
    one_le_prod fun x hx => (Rosser.blockSpec.mp (left x (mem_inter.mp hx).1).1).1.pos
  have u : (∏ x ∈ L ∪ D, x.1) ≤ (∏ x ∈ L, x.1) * (∏ x ∈ D, x.1) := by
    rw [← prod_union_inter]
    exact Nat.le_mul_of_pos_right _ pos
  apply (Nat.cast_le.mpr u).trans
  rw [Nat.cast_mul]
  refine (mul_le_mul l d (by positivity) (exp_pos _).le).trans_eq ?_
  rw [← exp_add,show 0.0125*a.v+0.0125*a.v = 0.025*a.v by ring]

#print axioms shortSupport
#print axioms rough
#print axioms joinedValid
end Gap287.G41.Roots
