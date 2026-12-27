import ThinLegal
import DivisorLoss

/-!
Identify the ordinary pool with all safe even divisors outside the
Fourier reserve. Both pools consist of eligible sites.
-/

noncomputable section
namespace Gap287.G23.Thinning

open Finset Real
open scoped Classical


open Gap287.G23.Center
open Gap287.G23.DivisorLoss (Window)

abbrev modulus (N : ℕ) := Nat.lcmUpto (DivisorLoss.limit N)

def pool (m N : ℕ) (A : Finset ℕ) := DivisorLoss.safe m N (modulus N) \ A

variable {m N n : ℕ} {S A : Finset ℕ}

theorem big_nat (h : Window N m) : 100 ≤ N := by
  have a : (100:ℝ) ≤ N := by linarith only [DivisorLoss.huge h.large]
  exact_mod_cast a

theorem window_right (h : Window N m) : 3*m ≤ N := by
  have a : 3*(m:ℝ) ≤ N := by linarith only [h.right]
  exact_mod_cast a

theorem window_left (h : Window N m) : N ≤ 4*m := by
  have a : (N:ℝ) ≤ 4*m := by linarith only [h.left,DivisorLoss.huge h.large]
  exact_mod_cast a

theorem window_step (h : Window N m) (inside : n ∈ Icc m N) :
    (n:ℚ)⁻¹ ≤ 4/(N:ℚ) := by
  have lo := (mem_Icc.mp inside).1
  have low := window_left h
  have cap := big_nat h
  have p : (0:ℚ) < n := Nat.cast_pos.mpr (by omega)
  have q : (0:ℚ) < N := Nat.cast_pos.mpr (by omega)
  rw [← one_div,div_le_div_iff₀ p q,one_mul]
  exact_mod_cast (by omega : N ≤ 4*n)

theorem reserve_eligible (h : Window N m)
    (kept : ∀ n ∈ Icc m N, n ∣ modulus N → n ∈ S)
    (sites : ∀ n ∈ A, Even n ∧ n ∣ modulus N ∧ N ≤ 2*n ∧ n < N)
    (protect : ∀ n ∈ A, n-1 ∈ S ∧ n+1 ∈ S) :
    ∀ n ∈ A, eligible m N (modulus N) S n := by
  intro n hn
  obtain ⟨e,d,l,r⟩ := sites n hn
  have p := big_nat h
  have top := window_right h
  exact ⟨e,d,by omega,r,kept n (mem_Icc.mpr ⟨by omega,r.le⟩) d,protect n hn⟩

theorem pool_eligible (h : Window N m)
    (kept : ∀ n ∈ Icc m N, n ∣ modulus N → n ∈ S) :
    ∀ n ∈ pool m N A, eligible m N (modulus N) S n := by
  intro n hn
  obtain ⟨inside,e,l,r,d,dl,dr⟩ := mem_filter.mp (mem_sdiff.mp hn).1
  have mp := DivisorLoss.window_pos h
  have le := (mem_Icc.mp l).1
  have ge := (mem_Icc.mp r).2
  exact ⟨e,d,by omega,by omega,kept n inside d,kept _ l dl,kept _ r dr⟩

theorem pool_inside (m N : ℕ) (A : Finset ℕ) : pool m N A ⊆ Icc m N :=
  fun _ hn => (mem_filter.mp (mem_sdiff.mp hn).1).1

theorem pool_size (h : Window N m) (tiny : (#A:ℝ) ≤ (N:ℝ)/1000) :
    0.289*N ≤ (#(pool m N A):ℝ) := by
  have lower := DivisorLoss.safe_size h
  have s : #(DivisorLoss.safe m N (modulus N)) ≤ #(pool m N A) + #A :=
    card_le_card_sdiff_add_card
  have r : (#(DivisorLoss.safe m N (modulus N)):ℝ) ≤ (#(pool m N A):ℝ) + #A := by
    exact_mod_cast s
  linarith only [lower,r,tiny]

#print axioms big_nat
#print axioms window_right
#print axioms window_left
#print axioms window_step
#print axioms reserve_eligible
#print axioms pool_eligible
#print axioms pool_inside
#print axioms pool_size
end Gap287.G23.Thinning
end
