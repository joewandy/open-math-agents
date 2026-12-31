import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Continuous exponent checks used after allocation in G41.
    These lemmas concern the algebra of log lengths only. -/

namespace Gap287.G41
set_option maxHeartbeats 5000000

/-- The unshared short divisor is in r and in both outside products.
    Bounds on their actual lengths are passed separately. -/
theorem fromSlots (ν b ρ W s r σ ε d s₀ r₀ d₀ f₀ : ℝ)
    (hw : W = ν-0.025-0.000002+ρ)
    (hb : 0.45 ≤ b ∧ b ≤ 0.57158)
    (hs : s₀ ≤ W) (hr : r₀ ≤ b-W)
    (hd : 3*d₀ ≤ 1.8998-2*b) (hf : f₀ ≤ 0.8998-2*W)
    (hq : σ ≤ 0.025-ρ) (he : ε ≤ ρ+0.000000002)
    (hs' : s ≤ s₀+0.0000001)
    (hr' : r ≤ r₀+0.0000041)
    (hd' : d ≤ d₀+0.0000001)
    (hf' : 2*r-d ≤ f₀+0.0000081)
    (hl : s+r+σ+ε ≥ 0.49999999995) :
    let B := ν+r+ε-0.025
    let X := s+r+σ+ε-0.025
    X ≥ 0.47499999995 ∧ B-X ≥ 0.000001 ∧
    B ≤ 0.57452 ∧ d ≤ 0.342 ∧
    2*B-d ≤ 0.89982 ∧ 2*B+3*d ≤ 1.89982 := by
  dsimp only
  obtain ⟨_,_⟩ := hb
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

/-- This includes the shift from main to auxiliary lengths and both losses
    at the reduced level. All frequencies use their actual windows. -/
theorem traceIdentities (ν r s σ ε d₁ d₂ g₁ g₂ f j : ℝ) :
    let B := ν+r+ε-0.025
    let X := s+r+σ+ε-0.025
    let H := 2*r+2*ε+s+σ+ν-1
    let K := ν-s-σ
    let d := d₁+d₂
    let g := g₁+g₂
    let U := 2*d₁-g₁
    let V := 2*d₂-g₂
    let C := ν+r-d₂
    let D := ν+r-d₁
    let T := f+d+j-g-2*ε
    let P := V+C-D
    let M := σ-d-2*r-2*ν
    let norm := f/2+d+j
    let E := 0.05+3*d/2+(B+X)/2-1
    H = B+X-0.95 ∧ K = B-X ∧ U+V = 2*d-g ∧ P = d-g₂ ∧
    C+V+(U-P-T)/2 = 1/2+(K-f+H-j)/2 ∧
    M+σ+2*ε+K+d+H+C+D = 2*B-d-0.90+2*(σ+ε-0.025) ∧
    M+norm+D+U+(V+P)/2 = E+(σ+ε-0.025)-g+(f-K)/2+(j-H) ∧
    2*C+V-31*(U+V)/16+2*f+2*σ+4*ε-2*j =
       2*B+0.05-31*d/8+31*g/16+2*f+2*(σ+ε)-2*j-g₂ ∧
    2*C-U = 2*B+0.05-2*d+g-2*ε-g₂ := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> ring

theorem windowGuards (B X d g g₂ ε : ℝ)
    (hX : 0.47499999995 ≤ X) (hgap : 0.000001 ≤ B-X) (hB : B ≤ 0.57452)
    (h1 : 2*B-d ≤ 0.89982) (he : 0 ≤ ε ∧ ε ≤ 0.025)
    (hg : 0 ≤ g₂ ∧ g₂ ≤ g ∧ g ≤ d) :
    let H := B+X-0.95
    let K := B-X
    let L := 2*d-g
    let P := d-g₂
    0.05 < d ∧ H < 0.20 ∧
    0.00017 < d-H-2*ε ∧ 0.05017 < d-K-H ∧
    0.05017 < d-2*K ∧ K+d+H-g-2*ε < L-0.05 ∧
    0 ≤ P ∧ P ≤ L ∧
    (g ≤ 0.6*d → P < (375/512)*L-0.001) := by
  dsimp only
  obtain ⟨_,_⟩ := he
  obtain ⟨_,_,_⟩ := hg
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | intro h; linarith | linarith

/-- The boosted estimate is used only on the smaller common-divisor branch.
    In the other branch the full reduction of the level is retained. -/
theorem rawPrices (B X d g f j : ℝ)
    (hgap : 0.000001 ≤ B-X) (hB : B ≤ 0.57452)
    (h1 : 2*B-d ≤ 0.89982) (h2 : 2*B+3*d ≤ 1.89982)
    (hg : 0 ≤ g) (hf : f ≤ B-X) (hj : j ≤ B+X-0.95) :
    let E := 0.05+3*d/2+(B+X)/2-1 + (f-(B-X))/2 + (j-(B+X-0.95))
    2*B-d-0.90 ≤ -0.00018 ∧
    E-g/2 ≤ -0.0000905 ∧
    E-g/2+7/64*(2*B+0.05-31*d/8+31*g/16+2*f+0.05-2*j) < -0.013 ∧
    (0.6*d ≤ g → E-g+7/64*(2*B+0.05-2*d+g) < -0.057) := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · linarith
  · linarith
  · linarith
  · intro h
    linarith

theorem smoothFixed (θ r s m : ℝ)
    (ht : 0 ≤ θ ∧ θ ≤ 0.025) (hr : r ≤ 0.185001) (hs : s ≤ 0.406)
    (hm : 0.465 ≤ m) (hl : 0.49999999995 ≤ θ+r+s) :
    2*r+s+m-1 > 0.008 ∧ 2*θ+s-m ≤ -0.009 ∧
    2*θ+r+s/2-1.5*m ≤ -0.259499 ∧
    2*θ+2*r+(s-m-1)/2+(7/64)*max 0 (2*s-θ) ≤ -0.0206855 := by
  obtain ⟨_,_⟩ := ht
  have h : max 0 (2*s-θ) ≤ (0.812:ℝ) := max_le (by linarith) (by linarith)
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

#print axioms fromSlots
#print axioms traceIdentities
#print axioms windowGuards
#print axioms rawPrices
#print axioms smoothFixed
end Gap287.G41
