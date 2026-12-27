import FiveScale
import Mathlib

noncomputable section
namespace Gap287.G23.Reserve
open Finset
open scoped Classical

def limit (N : ℕ) : ℕ := ⌊(N:ℝ)^(0.99:ℝ)⌋₊
def scale (N : ℕ) : ℝ := (N:ℝ)^(0.001:ℝ)

structure Supply (N : ℕ) (u : ℝ) (A J : Finset ℕ) : Prop where
  primes : ∀ j ∈ J, Nat.Prime j
  product : N < ∏ j ∈ J, j
  size : (#A:ℝ) ≤ (N:ℝ)/1000
  sites : ∀ n ∈ A, Even n ∧ n ∣ Nat.lcmUpto (limit N) ∧ N ≤ 2*n ∧ n < N
  clear : ∀ n ∈ A, ∀ z : ℕ, z+1=n ∨ n+1=z → ∀ p e : ℕ, Nat.Prime p → p^e ∣ z →
    Five.cutoff (Real.log N) u * ((p^e:ℕ):ℝ) ≤ N
  rows : ∀ p ∈ (limit N).primesLE, ∃ D : Finset ℕ, scale N ^ 6 ≤ (#D:ℝ) ∧
    ∀ d ∈ D, p ^ Nat.log p (limit N) ∣ d ∧ (N:ℝ) / (2 * scale N) < d ∧
      ∀ j ∈ J, ∃ n ∈ A, d ∣ n ∧ j ∣ n

end Gap287.G23.Reserve
