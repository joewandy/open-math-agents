import G41SBVRaw
import G41ShortProduct
import Mathlib.Data.List.Permutation
import Mathlib.Data.List.Prime

/-! Actual ordered prime lists. Repeated primes are retained. A fibre
is included in the distinct permutations of any one of its members. -/
noncomputable section
namespace Gap287.G41.SBV
open Finset Real Substitution
open scoped Classical
set_option maxHeartbeats 2900000

variable {V : ℝ} {R a n p : ℕ} {x y : List ℕ}

theorem slotLower (vp : 0 < V) (cut : (R:ℝ)^2 ≤ exp (0.058*V))
    (ha : 4 ≤ a) (hp : p ∈ bin V a) : R^2 ≤ p := by
  have h := ((memBin vp).mp hp).2
  rw [Reverse.physicalInterval vp] at h
  have le : (4:ℝ) ≤ a := by exact_mod_cast ha
  have low : 0.058*V ≤ V*((a:ℝ)/68) := by nlinarith only [le,vp]
  exact_mod_cast cut.trans ((exp_le_exp.mpr low).trans h.1)

private theorem coordinates (vp : 0 < V) (cut : (R:ℝ)^2 ≤ exp (0.058*V))
    (g : ∀ a ∈ x, 4 ≤ a) (hy : y ∈ lists V x) :
    y.length = x.length ∧ ∀ p ∈ y, Prime p ∧ R^2 ≤ p := by
  induction x generalizing y with
  | nil =>
    rw [lists,mem_singleton] at hy
    simp [hy]
  | cons a x ih =>
    rw [lists] at hy
    obtain ⟨⟨p,z⟩,m,rfl⟩ := mem_image.mp hy
    obtain ⟨hp,hz⟩ := mem_product.mp m
    obtain ⟨len,t⟩ := ih (fun b hb => g b (.tail _ hb)) hz
    refine ⟨by simp [len],?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl|w
    · exact ⟨Nat.prime_iff.mp ((memBin vp).mp hp).1,slotLower vp cut (g a (.head _)) hp⟩
    exact t q w

theorem countPos (V : ℝ) (x : List ℕ) (n : ℕ) : 0 ≤ Term.count V x n :=
  Nat.cast_nonneg _

theorem countWitness (e : Term.count V x n ≠ 0) :
    ∃ y ∈ lists V x, y.prod = n := by
  have ne : (Switched.fibre V x n).card ≠ 0 := fun a => e (by rw [Term.count,a,Nat.cast_zero])
  obtain ⟨y,hy⟩ := card_pos.mp (Nat.pos_of_ne_zero ne)
  exact ⟨y,mem_filter.mp hy⟩

theorem countBound (vp : 0 < V) (len : x.length ≤ 17)
    (g : ∀ a ∈ x, 4 ≤ a) (n : ℕ) : Term.count V x n ≤ 10^16 := by
  by_cases z : Term.count V x n = 0
  · rw [z];norm_num
  obtain ⟨y,hy,ey⟩ := countWitness z
  have data := coordinates (R := 0) vp (by simpa only [Nat.cast_zero,zero_pow (by decide : 2 ≠ 0)] using (exp_pos (0.058*V)).le) g (y := y)
  obtain ⟨ly,pr⟩ := data hy
  have sub : Switched.fibre V x n ⊆ y.permutations.toFinset := by
    intro w hw
    obtain ⟨mw,ew⟩ := mem_filter.mp hw
    have ps := (coordinates (R := 0) vp (by simpa only [Nat.cast_zero,zero_pow (by decide : 2 ≠ 0)] using (exp_pos (0.058*V)).le) g mw).2
    exact List.mem_toFinset.mpr (List.mem_permutations.mpr
      (perm_of_prod_eq_prod (ew.trans ey.symm) (fun p h => (ps p h).1) fun p h => (pr p h).1))
  have c := (card_le_card sub).trans (List.toFinset_card_le _)
  rw [List.length_permutations,ly] at c
  have u : Nat.factorial 17 ≤ 10^16 := by decide
  unfold Term.count
  exact_mod_cast (c.trans ((Nat.factorial_le len).trans u))

theorem countRough (vp : 0 < V) (cut : (R:ℝ)^2 ≤ exp (0.058*V))
    (g : ∀ a ∈ x, 4 ≤ a) (n : ℕ) (e : Term.count V x n ≠ 0)
    (p : ℕ) (pp : p.Prime) (d : p ∣ n) : R^2 ≤ p := by
  obtain ⟨y,hy,rfl⟩ := countWitness e
  have pr := (coordinates vp cut g hy).2
  exact (pr p (mem_list_primes_of_dvd_prod (Nat.prime_iff.mp pp)
    (fun q hq => (pr q hq).1) d)).2

theorem countLower (vp : 0 < V) (cut : (R:ℝ)^2 ≤ exp (0.058*V))
    (g : ∀ a ∈ x, 4 ≤ a) (len : 1 ≤ x.length) (n : ℕ)
    (e : Term.count V x n ≠ 0) : R^2 ≤ n := by
  obtain ⟨y,hy,rfl⟩ := countWitness e
  obtain ⟨l,pr⟩ := coordinates vp cut g hy
  obtain ⟨p,hp⟩ := y.exists_mem_of_ne_nil (by rintro rfl; simp at l; omega)
  exact (pr p hp).2.trans (Nat.le_of_dvd (prodPositive vp hy) (List.dvd_prod hp))

#print axioms countBound
#print axioms countRough
#print axioms countLower
end Gap287.G41.SBV
