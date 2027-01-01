import G41HBSeries
import G41HBColumn

/-! Separated families on the scaled long variable. The expansion is required
only on the two exact residue classes and the original product interval. -/
noncomputable section
namespace Gap287.G41.HB.Dilated
open Finset Real Windows Separate Gap287.G41.Double
open scoped Classical
set_option maxHeartbeats 3200000

structure Piece where
  I : Type
  J : Type
  f : Double.Family I J
  fixedWeight : I → ℂ

def Ready (x : ℝ) (F N : ℕ) (M' : ℝ) (p : Piece) : Prop :=
  (∀ i ∈ p.f.outside, ‖p.fixedWeight i‖ ≤ 1) ∧
  ∀ (mp : 1 ≤ M') (γ : ℕ → ℂ),
    (∀ S : ℝ, ∀ U : ℕ, 1 ≤ S → S*Rates.tolerance (log x) ≤ N →
      Rates.prepared (log x) S F U N γ) →
    (∀ n : ℕ, truncate (Rates.cutoff (log x)) γ n ≠ 0 →
      (N:ℝ)/exp ((log x)^(0.05:ℝ)) ≤ n ∧ n ≤ N) →
    ∀ b : p.I → ℕ → ℂ,
    (∀ i ∈ p.f.outside, ∀ u ∈ Icc 0 (Rates.window mp).Y,
      b i u ≠ 0 → M' ≤ u ∧ (u:ℝ) ≤ 4*M') →
    (∀ i ∈ p.f.outside, (∑ u ∈ Icc 0 (Rates.window mp).Y, ‖b i u‖^2) ≤
      M'*Rates.weights (log x)) →
    ‖p.f.weighted (Rates.window mp) N (truncate (Rates.cutoff (log x)) γ) b‖ ≤
      M'*N*(Real.sqrt (Real.sqrt (Rates.cutoff (log x))))⁻¹

variable {F B M U N k : ℕ} {x l u : ℝ} {c a : ZMod F}
  {K α : ℕ → ℝ} {β : ℕ → ℕ → ℂ} {p : Piece}

def Packed (x : ℝ) (c : ZMod F) (K : ℕ → ℝ) (B : ℕ) (l u : ℝ) : Prop :=
  ∀ (M U N : ℕ), Size x M U N → log N/log x ∈ Set.Icc l u →
    ∀ a : ZMod F, IsUnit a →
    ∃ (κ : Type) (T : Finset κ) (z : κ → ℂ) (p : κ → Piece),
      (∑ i ∈ T, ‖z i‖) ≤ exp ((log x)^(0.036:ℝ)) ∧
      (∀ i ∈ T, Ready x F N ((B:ℝ)*M) (p i)) ∧
      ∀ m n : ℕ, Matches x B M U N c a m n →
        (K (m*n):ℂ) = ∑ i ∈ T, z i * (p i).f.labelled (p i).fixedWeight ((B*m)*n)

theorem rowSubset (s : Size x M U N) (mp : 1 ≤ (B:ℝ)*M) :
    rows B M U ⊆ Icc 0 (Rates.window mp).Y := by
  intro y hy
  apply mem_Icc.mpr
  refine ⟨Nat.zero_le _,(Nat.cast_le (α:=ℝ)).mp ?_⟩
  change (y:ℝ) ≤ ((⌈5*((B:ℝ)*M)⌉₊:ℕ):ℝ)
  exact (support B s y hy).2.trans
    ((by linarith only [mp] : 4*((B:ℝ)*M) ≤ 5*((B:ℝ)*M)).trans (Nat.le_ceil _))

theorem longEnergy [NeZero F] (h : Marked.Height k (log x)) (xp : 0 < x)
    (bp : 0 < B) (s : Size x M U N) (t : Square x M U α) (r : ZMod F)
    {I : Type} (fixedWeight : I → ℂ) (i : I) (hi : ‖fixedWeight i‖ ≤ credit x) :
    (∑ y ∈ Icc 0 (Rates.window (atLeast bp s)).Y,
      ‖Double.Family.long (rows B M U) fixedWeight (coeff B r α) i y‖ ^ 2) ≤
      (B:ℝ)*M*Rates.weights (log x) := by
  rw [Double.Family.longEnergy (w:=Rates.window (atLeast bp s)) fixedWeight (coeff B r α)
    (rowSubset s (atLeast bp s)) i]
  exact preserve h xp bp s t r hi

def Piece.value (p : Piece) (x : ℝ) (B M U N : ℕ) (mp : 1 ≤ (B:ℝ)*M)
    (r : ZMod F) (α : ℕ → ℝ) (γ : ℕ → ℂ) :=
  p.f.weighted (Rates.window mp) N (truncate (Rates.cutoff (log x)) γ)
    (Double.Family.long (rows B M U) p.fixedWeight (coeff B r α))

theorem Piece.pull [NeZero F] (p : Piece) (bp : 0 < B) (s : Size x M U N)
    (r : ZMod F) (α : ℕ → ℝ) (γ : ℕ → ℂ) :
    p.value x B M U N (atLeast bp s) r α γ =
      bilinear x B M U N r α γ (p.f.labelled p.fixedWeight) := by
  unfold Piece.value Double.Family.long
  rw [p.f.weightedEq]
  exact Dilated.pull bp (rowSubset s (atLeast bp s)) x N r α γ (p.f.labelled p.fixedWeight)

theorem Ready.norm [NeZero F] (ready : Ready x F N ((B:ℝ)*M) p)
    (h : Marked.Height k (log x)) (xp : 0 < x) (bp : 0 < B)
    (s : Size x M U N) (t : Square x M U α) (r : ZMod F) (e : Input x a N β) :
    ‖p.value x B M U N (atLeast bp s) r α (β 1)‖ ≤ (B:ℝ)*M*N*factor x := by
  apply ready.2 (atLeast bp s) (β 1)
    (fun _ _ sp sn => e.prepare h xp s sp sn) (fun n nz => e.spread n (kept_ne (x:=x) (γ:=β 1) nz))
    (Double.Family.long (rows B M U) p.fixedWeight (coeff B r α))
  · exact fun i _ y _ => Double.Family.longOn p.fixedWeight (coeff B r α) (support B s) i y
  intro i hi
  exact longEnergy h xp bp s t r p.fixedWeight i ((ready.1 i hi).trans
    (one_le_exp (rpow_nonneg (zero_le_one.trans h.vp) _)))
theorem Packed.estimate [NeZero F] (packed : Packed x c K B l u)
    (h : Marked.Height k (log x)) (xp : 0 < x) (bp : 0 < B)
    (small : (B:ℝ) ≤ exp ((log x)^(0.005:ℝ))) (hc : IsUnit c) (max : ℕ → ℝ) :
    Estimate x c K l u max := by
  intro a M U N α β s nu t e inside _
  obtain ⟨κ,T,z,p,cost,ready,expand⟩ := packed M U N s nu a e.unit
  apply recombineBound h bp small hc e inside α T z
    (fun i => (p i).f.labelled (p i).fixedWeight) expand cost
  intro i hi
  rw [← (p i).pull bp s]
  exact (ready i hi).norm h xp bp s t _ e

#print axioms rowSubset
#print axioms longEnergy
#print axioms Piece.pull
#print axioms Ready.norm
#print axioms Packed.estimate
end Gap287.G41.HB.Dilated
end
