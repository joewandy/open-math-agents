import G41Rate
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Explicit short and one-long-coordinate polynomials on one system
of integer forms. R is the extended wheel (including a reservation). -/
noncomputable section
namespace Gap287.G41.Polynomial
open Finset Real Rate
open scoped Classical

set_option maxHeartbeats 1400000

def ordinary (V : ℝ) : Finset ℕ := Icc 1 ⌊exp (cut V)⌋₊
def extended (V : ℝ) : Finset ℕ := Ioc ⌊exp (cut V)⌋₊ ⌊exp (0.474*V)⌋₊
def allowed (V : ℝ) (R : ℕ) := (ordinary V).filter fun m => m.Coprime R

def y (k : ℕ) (V : ℝ) (m : ℕ) := 1/(1 + log (m:ℝ)/height k V)
def I (k : ℕ) (V : ℝ) (R : ℕ) := ∑ m ∈ allowed V R, (y k V m)^2 / m
def J (k : ℕ) (V : ℝ) (R : ℕ) := ∑ m ∈ allowed V R, y k V m / m

def rows (k : ℕ) (V : ℝ) (R : ℕ) (l : Option ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset (fun j : Fin k =>
    if l = some j.val then extended V else ordinary V)).filter fun m =>
    Squarefree (∏ i, m i) ∧ (∏ i, m i).Coprime R ∧
      ((∏ i, if l = some i.val then 1 else m i : ℕ) : ℝ) ≤ exp (0.0125*V)

def factor (T : ℕ → ℕ → ℕ) (n i p : ℕ) (E : Finset ℕ) : ℝ :=
  1/(p:ℝ) - if i ∉ E ∧ p ∣ T i n then 1 else 0

def poly (k : ℕ) (V : ℝ) (R : ℕ) (T : ℕ → ℕ → ℕ)
    (l : Option ℕ) (E : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ m ∈ rows k V R l, ∏ i : Fin k,
    (if l = some i.val then (1:ℝ) else y k V (m i)) *
      ∏ p ∈ (m i).primeFactors, factor T n i.val p E

def component (k : ℕ) (V w : ℝ) (R : ℕ) (T : ℕ → ℕ → ℕ)
    (i n : ℕ) : ℝ :=
  J k V R / (w*V) * poly k V R T (some i) ∅ n

variable {V : ℝ} {p R k n : ℕ} {T : ℕ → ℕ → ℕ}

theorem ordinaryBound {m : ℕ} (a : m ∈ ordinary V) :
    0 < m ∧ log (m:ℝ) ≤ cut V := by
  obtain ⟨lm,hm⟩ := mem_Icc.mp a
  have pos : 0 < m := lm
  exact ⟨pos,(log_le_iff_le_exp (by positivity)).mpr ((Nat.cast_le.mpr hm).trans
    (Nat.floor_le (exp_pos _).le))⟩

theorem divide {m t : ℕ} (a : m ∈ ordinary V) (b : p ∈ m.primeFactors)
    (vp : 0 < V) (pt : t.Prime) (ht : V ≤ log (t:ℝ)) : ¬ p ∣ t := by
  obtain ⟨pm,lm⟩ := ordinaryBound a
  have pr := Nat.prime_of_mem_primeFactors b
  have le := Nat.le_of_dvd pm (Nat.dvd_of_mem_primeFactors b)
  intro h
  have eq := (Nat.prime_dvd_prime_iff_eq pr pt).mp h
  have g := log_le_log (Nat.cast_pos.mpr pr.pos) (show (p:ℝ) ≤ m by exact_mod_cast le)
  rw [eq] at g
  unfold cut at lm
  linarith

/-- Erasing only the indicated roots leaves the actual short polynomial
unchanged on simultaneous prime hits, coefficient by coefficient. -/
theorem erase {E : Finset ℕ} (vp : 0 < V)
    (hits : ∀ i ∈ E, (T i n).Prime ∧ V ≤ log (T i n:ℝ)) :
    poly k V R T none ∅ n = poly k V R T none E n := by
  unfold poly
  apply sum_congr rfl
  intro m hm
  apply prod_congr rfl
  intro i _
  congr 1
  apply prod_congr rfl
  intro p hp
  have om : m i ∈ ordinary V := by
    simpa using Fintype.mem_piFinset.mp (mem_filter.mp hm).1 i
  by_cases hei : i.val ∈ E
  · obtain ⟨pr,gt⟩ := hits i.val hei
    simp [factor,divide om hp vp pr gt]
  · simp [factor,hei]

theorem first {m : ℕ} (h : m ∈ allowed V R) :
    0 < m ∧ log (m:ℝ) ≤ cut V ∧ m.Coprime R := by
  obtain ⟨a,b⟩ := mem_filter.mp h
  exact ⟨(ordinaryBound a).1,(ordinaryBound a).2,b⟩

theorem Ipos (k : ℕ) (R : ℕ) (vp : 0 < V) : 1 ≤ I k V R := by
  have a : (1:ℕ) ∈ allowed V R := by
    rw [allowed,mem_filter,ordinary,mem_Icc]
    exact ⟨⟨le_rfl,Nat.le_floor (by
      rw [Nat.cast_one,Real.one_le_exp_iff]
      unfold cut; positivity)⟩,Nat.coprime_one_left _⟩
  have h := single_le_sum (f := fun m => (y k V m)^2/(m:ℝ)) (by intro m _; positivity) a
  simpa [y,I] using h

#print axioms ordinaryBound
#print axioms divide
#print axioms erase
#print axioms first
#print axioms Ipos
end Gap287.G41.Polynomial
