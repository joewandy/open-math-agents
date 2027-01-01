import G41HBShifts
import G41DoubleCount
import G41DoubleRates
import G41DoublePhi

/-! Count inner labels by grouping equal moving moduli. The coefficient
mask may be arbitrary and the bound covers the entire smooth window. -/
noncomputable section
namespace Gap287.G41.HB.Shifts
open Finset Real Windows Gap287.G41.Double
open scoped Classical SchwartzMap
set_option maxHeartbeats 2200000

variable {v x : ℝ} {k M U N i w u n : ℕ} {b : Forms} {H : Finset ℕ} {J : Type*}

theorem majorRange (h : Marked.Height b.k (log x)) (xp : 0 < x)
    (hi : i ∈ range b.k) (s : Size x M U N) (mp : 1 ≤ (b.c i:ℝ)*M) {j : ℕ}
    (nz : major j (zero_lt_one.trans_le mp) u ≠ 0)
    (hn : n ∈ Icc 1 N) : Range b i x (u*n) := by
  have p := zero_lt_one.trans_le mp
  rw [majorApply] at nz
  apply onSupport h xp hi s _ _ hn
  · by_contra! z
    have l : (u:ℝ)/((b.c i:ℝ)*M) ≤ 1/2 := (div_le_iff₀ p).mpr (by linarith only [z])
    exact nz (by rw [Erdos287.DICutoff.phi_eq_zero_left l,Complex.ofReal_zero])
  by_contra! z
  exact nz (by rw [phiZero j p u (Or.inr z),Complex.ofReal_zero])

theorem charge (h : Marked.Height k v) (m : (H.card:ℝ) ≤ v^4)
    (T : Finset J) (modulus : J → ℕ) (event : J → Prop)
    (mult : ∀ r, (∑ j ∈ T, mark (modulus j = r)) ≤ allowance v)
    (active : ∀ j ∈ T, event j → Squarefree (modulus j) ∧
      ((modulus j).primeFactors.card:ℝ) ≤ 2*v^(0.03:ℝ) ∧ (modulus j).primeFactors ⊆ H) :
    (∑ j ∈ T, mark (event j)) ≤ Rates.weights v := by
  let S := Cap.moduli 1 v H
  calc
    _ ≤ ∑ j ∈ T, ∑ r ∈ S, mark (modulus j = r) := by
      refine sum_le_sum fun j hj => markUnion S (fun r => modulus j = r) ?_
      intro hit
      obtain ⟨sq,rank,sub⟩ := active j hj hit
      exact ⟨modulus j,member sq rank sub,rfl⟩
    _ ≤ ∑ _r ∈ S, allowance v := by rw [sum_comm]; exact sum_le_sum fun r _ => mult r
    _ = (S.card:ℝ) * allowance v := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right (count h m 1)
      (show 0 ≤ allowance v from (exp_pos _).le)).trans (fit h)

theorem Range.byDivisors (e : Range b i x w) (h : Marked.Height b.k (log x))
    (T : Finset J) (modulus : J → ℕ) (event : J → Prop)
    (mult : ∀ r, (∑ j ∈ T, mark (modulus j = r)) ≤ allowance (log x))
    (active : ∀ j ∈ T, event j → Squarefree (modulus j) ∧
      ((modulus j).primeFactors.card:ℝ) ≤ 2*(log x)^(0.03:ℝ) ∧ modulus j ∣ product b i w) :
    (∑ j ∈ T, mark (event j)) ≤ Rates.weights (log x) := by
  apply charge h (e.card h) T modulus event mult
  intro j hj hit
  obtain ⟨sq,rank,d⟩ := active j hj hit
  refine ⟨sq,rank,?_⟩
  intro p hp
  obtain ⟨pr,dp,-⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.mem_primeFactors.mpr ⟨pr,dp.trans d,e.nonzero⟩

theorem Range.byRoots (e : Range b i x w) (h : Marked.Height b.k (log x))
    (T : Finset J) (modulus target : J → ℕ) (event : J → Prop)
    (mult : ∀ r, (∑ j ∈ T, mark (modulus j = r)) ≤ allowance (log x))
    (sq : ∀ j ∈ T, Squarefree (modulus j))
    (rank : ∀ j ∈ T, ((modulus j).primeFactors.card:ℝ) ≤ 2*(log x)^(0.03:ℝ))
    (root : ∀ j ∈ T, ∀ p ∈ (modulus j).primeFactors, ∃ t ∈ range b.k,
      target j + b.h t ≡ b.h i [MOD p])
    (on : ∀ j ∈ T, event j → w ≡ target j [MOD modulus j]) :
    (∑ j ∈ T, mark (event j)) ≤ Rates.weights (log x) := by
  apply charge h (e.card h) T modulus event mult
  exact fun j hj hit => ⟨sq _ hj,rank _ hj,e.roots (on j hj hit) (root j hj)⟩

#print axioms majorRange
#print axioms charge
#print axioms Range.byDivisors
#print axioms Range.byRoots
end Gap287.G41.HB.Shifts
end
