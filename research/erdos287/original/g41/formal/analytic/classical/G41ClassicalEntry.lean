import Mathlib.Data.Nat.Totient
import Mathlib.Data.Int.ModEq
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! A common centred entry and the Type I separated-weight interface.
The moduli and all inverse residues here are ordinary natural numbers.
A is signed. The modulus t is the product of the two partner slots. -/
noncomputable section
namespace Gap287.G41.Smooth
open Finset Real
open scoped Classical

def entry (f B : ℕ) (A : ℤ) (a₀ q t b n : ℕ) : ℝ :=
  (if n ≡ a₀ [MOD f] ∧ n ≡ b [MOD q] ∧ ((B*n:ℕ):ℤ) ≡ A [ZMOD t]
    then 1 else 0) -
  (if n ≡ a₀ [MOD f] ∧ n.Coprime (q*t) then 1 / ((q*t).totient:ℝ) else 0)

structure Good (f B : ℕ) (A : ℤ) (a₀ q t b : ℕ) : Prop where
  fq : f.Coprime q
  main : (f*q).Coprime t
  den : B.Coprime t
  num : A.natAbs.Coprime t
  fixed : a₀.Coprime f
  residue : b.Coprime q

def loss (w : ℝ) := exp (w/10^8)

structure Block (ι : Type) where
  f : ℕ
  B : ℕ
  A : ℤ
  a₀ : ℕ
  d : ℕ
  r : ℕ
  C : ℕ
  Q : Finset ℕ
  I : Finset ℕ
  S : Finset ℕ
  L : ℕ → Finset ι
  b : ℕ → ι → ℕ
  α : ℕ → ℕ → ℂ
  β : ℕ → ℕ → ℂ
  γ : ℕ → ι → ℂ

variable {ι : Type}

def Block.kernel (P : Block ι) (n : ℕ) : ℂ :=
  ∑ q ∈ P.Q, ∑ i ∈ P.I, ∑ c ∈ P.S, ∑ l ∈ P.L q,
    P.α q i * P.β q c * P.γ q l *
      (entry P.f P.B P.A P.a₀ q (i*c) (P.b q l) n : ℂ)

structure Block.Valid (P : Block ι) (w : ℝ) : Prop where
  fp : 0 < P.f
  bp : 0 < P.B
  dp : 0 < P.d
  rp : 0 < P.r
  cp : 0 < P.C
  more : 1 < P.B*P.f*P.d
  nz : P.A ≠ 0
  smallF : (P.f:ℝ) ≤ loss w
  smallB : (P.B:ℝ) ≤ loss w
  smallA : (P.A.natAbs:ℝ) ≤ loss w
  qs : P.Q ⊆ Ico P.d (2*P.d)
  rows : P.I ⊆ Ico P.r (2*P.r)
  cols : P.S ⊆ Ico P.C (2*P.C)
  qhi : log P.d ≤ 0.025*w
  rhi : log P.r ≤ 0.185001*w
  shi : log P.C ≤ 0.406*w
  upper : log P.r + log P.C ≤ 0.57452*w
  lower : 0.49999999995*w ≤ log P.d + log P.r + log P.C
  rowBound : ∀ q ∈ P.Q, ∀ i ∈ P.I, ‖P.α q i‖ ≤ loss w
  colBound : ∀ q ∈ P.Q, ∀ c ∈ P.S, ‖P.β q c‖ ≤ loss w
  labels : ∀ q ∈ P.Q, (∑ l ∈ P.L q, ‖P.γ q l‖) ≤ loss w
  good : ∀ q ∈ P.Q, ∀ i ∈ P.I, ∀ c ∈ P.S, ∀ l ∈ P.L q,
    P.α q i * P.β q c * P.γ q l ≠ 0 → Good P.f P.B P.A P.a₀ q (i*c) (P.b q l)

/-- The expansion need hold only for products in the original long and
short rectangle. The outer sum of absolute coefficients is charged once. -/
def Packed (x y : ℝ) (K : ℕ → ℝ) : Prop :=
  ∃ (ι κ : Type) (T : Finset κ) (z : κ → ℂ) (P : κ → Block ι),
    (∀ k ∈ T, (P k).Valid (log x)) ∧ (∑ k ∈ T, ‖z k‖) ≤ loss (log x) ∧
      ∀ n : ℕ, y < n → (n:ℝ) < x → (K n:ℂ) = ∑ k ∈ T, z k * (P k).kernel n

end Gap287.G41.Smooth
end
