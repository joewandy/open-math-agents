import G41DoublePanelPair

/-! The exact signed sum of (10). Both label pairs are outside h and h′.
The remaining complete sum runs over c and z without the rotation index. -/
noncomputable section
namespace Gap287.G41.Double
open Gap287.G41.Projection
open scoped Classical
set_option maxHeartbeats 2400000

open Finset Erdos287
universe a₀ b₀
variable {A : Type a₀} {B : Type b₀}

namespace Panel
variable (d : Panel A B) {i i' : A} {j j' : B} {h h' : ℤ} {W : ℝ}

def kernel (d : Panel A B) (U V n c z : ℤ) : ℂ :=
  if IsCoprime (U*z) (V*c) then
    (d.smooth c z:ℂ) *
      wave (((n*chooseResidue (U*z) (V*c) 1:ℤ):ℚ)/(V*c:ℤ))
  else 0

def complete (U V n : ℤ) :=
  ∑ c ∈ d.C, ∑ z ∈ d.Z, d.kernel U V n c z

def n (i : A) (j : B) (i' : A) (j' : B) (h h' : ℤ) :=
  d.p.α * d.p.t * d.reduced i j i' j' h h'

def channel (l : ℕ → ℂ) (H : ℤ → ℂ)
    (i : A) (j : B) (i' : A) (j' : B) (h h' : ℤ) : ℂ :=
  if d.p.R ∣ d.diff i j i' j' h h' then
    (d.weight i j*l (d.x i j)*H h)*star (d.weight i' j'*l (d.x i' j')*H h') *
      d.complete (d.u i i') (d.v j j') (d.n i j i' j' h h')
  else 0

def signed (W : ℝ) (l : ℕ → ℂ) (H : ℤ → ℂ) :=
  ∑ i ∈ d.left, ∑ j ∈ d.right, ∑ i' ∈ d.left, ∑ j' ∈ d.right,
    ∑ h ∈ frequencies W, ∑ h' ∈ frequencies W, d.channel l H i j i' j' h h'

theorem fullEq (hi : i ∈ d.left) (hj : j ∈ d.right) (hh : h ∈ frequencies W)
    (hi' : i' ∈ d.left) (hj' : j' ∈ d.right) (hh' : h' ∈ frequencies W)
    (e : d.p.R ∣ d.diff i j i' j' h h') (l : ℕ → ℂ) (H : ℤ → ℂ) :
    ((d.packet W).twist l H).full (i,j,h) (i',j',h') =
      d.complete (d.u i i') (d.v j j') (d.n i j i' j' h h') := by
  change (∑ c ∈ d.C, ∑ z ∈ d.Z, (d.smooth c z:ℂ) *
    dual d.p (d.row i j h) (d.row i' j' h') (d.split i j i' j') c z) = _
  unfold complete
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro z _
  simp only [dual,jointPhase,d.uEq hi,d.vEq hj,(d.pair hi hj hh hi' hj' hh' e).1,
    kernel,n,mul_ite,mul_zero]

theorem channelEq (hi : i ∈ d.left) (hj : j ∈ d.right) (hh : h ∈ frequencies W)
    (hi' : i' ∈ d.left) (hj' : j' ∈ d.right) (hh' : h' ∈ frequencies W)
    (l : ℕ → ℂ) (H : ℤ → ℂ) :
    let a := (d.packet W).twist l H
    let s := (i,j,h)
    let t := (i',j',h')
    (if a.p.R ∣ a.diff s t then a.weight s*star (a.weight t)*a.full s t else 0) =
      d.channel l H i j i' j' h h' := by
  intro a s t
  have y (i : A) (j : B) (h : ℤ) : a.weight (i,j,h) = d.weight i j * l (d.x i j) * H h := by
    change d.weight i j * l (d.row i j h).a.natAbs * H h = _
    rw [d.actual,Int.natAbs_natCast]
  have u : a.diff s t = d.diff i j i' j' h h' := by
    change h*(d.row i' j' h').a-h'*(d.row i j h).a = _
    rw [d.actual,d.actual,diff]
  rw [u,channel]
  change (if d.p.R ∣ d.diff i j i' j' h h' then
    a.weight (i,j,h)*star (a.weight (i',j',h'))*a.full (i,j,h) (i',j',h') else 0) = _
  by_cases e : d.p.R ∣ d.diff i j i' j' h h'
  · rw [ite_eq_left e,ite_eq_left e,y,y]
    exact congrArg (_ * ·) (d.fullEq hi hj hh hi' hj' hh' e l H)
  rw [ite_eq_right e,ite_eq_right e]

theorem signedEq (W : ℝ) (l : ℕ → ℂ) (H : ℤ → ℂ) :
    ((d.packet W).twist l H).signed = d.signed W l H := by
  let a := (d.packet W).twist l H
  let Y := d.left ×ˢ d.right ×ˢ frequencies W
  let t (s u : A × B × ℤ) :=
    if a.p.R ∣ a.diff s u then a.weight s * star (a.weight u) * a.full s u else 0
  change (∑ s ∈ Y, ∑ u ∈ Y, t s u) = _
  simp only [Y,sum_product,signed]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  conv_lhs => rw [sum_comm]
  apply sum_congr rfl
  intro i' hi'
  conv_lhs => rw [sum_comm]
  apply sum_congr rfl
  intro j' hj'
  apply sum_congr rfl
  intro h hh
  apply sum_congr rfl
  intro h' hh'
  exact d.channelEq hi hj hh hi' hj' hh' l H

theorem positiveSigned (W : ℝ) (l : ℕ → ℂ) (H : ℤ → ℂ) :
    0 ≤ (d.signed W l H).re := by
  rw [← d.signedEq,← Packet.costEq]
  exact Packet.nonneg _

#print axioms fullEq
#print axioms signedEq
#print axioms positiveSigned
end Panel
end Gap287.G41.Double
