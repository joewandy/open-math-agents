import G41DoubleGcd
import G41DoubleEnvelope
import Erdos287.DIPoisson.Truncation

/-! Build an enlarged packet using a genuine finite product of two
independent label sets and all nonzero signed frequencies. The coefficients
may depend jointly on the two labels, but never on the frequency. -/
noncomputable section
namespace Gap287.G41.Double
open Gap287.G41.Projection
open scoped Classical
set_option maxHeartbeats 2400000

open Finset Erdos287
universe a₀ b₀
variable {A : Type a₀} {B : Type b₀}

namespace Packet
variable {SlotId : Type*}

def twist (p : Packet SlotId) (l : ℕ → ℂ) (H : ℤ → ℂ) : Packet SlotId :=
  {p with weight := fun i => p.weight i * l (p.row i).a.natAbs * H (p.row i).h}

end Packet

def frequencies (W : ℝ) := (DIPoisson.finiteFrequencies ⌊W⌋₊).erase 0

structure Panel (A : Type a₀) (B : Type b₀) where
  p : Base
  positive : 0 < p.R
  left : Finset A
  right : Finset B
  one : A → ℕ
  two : B → ℕ
  weight : A → B → ℂ
  onePos : ∀ i ∈ left, 0 < one i
  twoPos : ∀ j ∈ right, 0 < two j
  unit₁ : ∀ i ∈ left, IsCoprime p.R (one i:ℤ)
  unit₂ : ∀ j ∈ right, IsCoprime p.R (two j:ℤ)
  cross : ∀ i ∈ left, ∀ j ∈ right, (one i).Coprime (two j)
  C : Finset ℤ
  Z : Finset ℤ
  cnz : ∀ c ∈ C, c ≠ 0
  smooth : ℤ → ℤ → ℝ
  pos : ∀ c ∈ C, ∀ z ∈ Z, 0 ≤ smooth c z

namespace Panel
variable (d : Panel A B) {i i' : A} {j j' : B}

def x (i : A) (j : B) := d.one i * d.two j
def rotation (i : A) (j : B) (h : ℤ) := chooseResidue (d.x i j) d.p.R h
def row (i : A) (j : B) (h : ℤ) : Row where
  a₁ := d.one i
  a₂ := d.two j
  h := h
  x := 0
  J := 0
  k := (h - d.rotation i j h * (d.x i j:ℤ))/(d.p.d₁*d.p.d₂)

def split (i : A) (j : B) (i' : A) (j' : B) :=
  gcdParts (d.one i) (d.two j) (d.one i') (d.two j')

theorem actual (i : A) (j : B) (h : ℤ) : (d.row i j h).a = (d.x i j:ℤ) :=
  (Nat.cast_mul _ _).symm

theorem unit (hi : i ∈ d.left) (hj : j ∈ d.right) :
    IsCoprime d.p.R (d.x i j:ℤ) := by
  rw [x,Nat.cast_mul]
  exact (d.unit₁ _ hi).mul_right (d.unit₂ _ hj)

theorem loc (i : A) (j : B) (h : ℤ) :
    d.rotation i j h ∈ Ico 0 d.p.R :=
  mem_Ico.mpr (chooseBounds _ _ _ d.positive)

theorem frozen (hi : i ∈ d.left) (hj : j ∈ d.right) (h : ℤ) :
    h ≡ d.rotation i j h * (d.x i j:ℤ) [ZMOD d.p.R] := by
  rw [mul_comm]
  exact (chooseSpec (d.unit hi hj).symm h).symm

theorem retain (hi : i ∈ d.left) (hj : j ∈ d.right) (h : ℤ) :
    Bridge.Retain {d.p with j := d.rotation i j h} (d.row i j h) := by
  have q := d.frozen hi hj h
  constructor
  · rw [d.actual]
    exact q
  have dv : d.p.d₁*d.p.d₂ ∣ d.p.R :=
    ⟨d.p.q*d.p.Δ,by unfold Base.R Base.P; ring⟩
  rw [d.actual]
  change h = d.rotation i j h * (d.x i j:ℤ) +
    d.p.d₁*d.p.d₂*((h - d.rotation i j h * (d.x i j:ℤ))/(d.p.d₁*d.p.d₂))
  rw [Int.mul_ediv_cancel' (dv.trans (Int.modEq_iff_dvd.mp q.symm))]
  ring

theorem factors (hj : j ∈ d.right) (hj' : j' ∈ d.right)
    (i i' : A) (h h' : ℤ) :
    Factors (d.split i j i' j') (d.row i j h) (d.row i' j' h') :=
  partsSpec (d.twoPos j hj) (d.twoPos j' hj') rfl rfl rfl rfl

theorem deltaUnit (hj : j ∈ d.right) : IsCoprime d.p.Δ (d.two j:ℤ) :=
  (d.unit₂ _ hj).of_mul_left_left.of_mul_left_left.of_mul_left_right

theorem colour (hi : i ∈ d.left) (hj : j ∈ d.right)
    (hi' : i' ∈ d.left) (hj' : j' ∈ d.right) :
    IsCoprime ((d.split i j i' j').U d.p) (d.split i j i' j').V := by
  apply splitCoprime (d.factors hj hj' i i' 0 0)
  exact (((d.deltaUnit hj).mul_right (d.deltaUnit hj')).mul_left
    ((intCoprime (d.cross i hi j hj)).mul_right (intCoprime (d.cross i hi j' hj')))).mul_left
    ((intCoprime (d.cross i' hi' j hj)).mul_right (intCoprime (d.cross i' hi' j' hj')))

def packet (W : ℝ) : Packet (A × B × ℤ) where
  p := d.p
  positive := d.positive
  slots := d.left ×ˢ d.right ×ˢ frequencies W
  row t := d.row t.1 t.2.1 t.2.2
  weight t := d.weight t.1 t.2.1
  rotation t := d.rotation t.1 t.2.1 t.2.2
  split t u := d.split t.1 t.2.1 u.1 u.2.1
  unit := by
    intro t ht
    simp only [mem_product] at ht
    rw [d.actual]
    exact d.unit ht.1 ht.2.1
  loc t _ := d.loc t.1 t.2.1 t.2.2
  retain := by
    intro t ht
    simp only [mem_product] at ht
    exact d.retain ht.1 ht.2.1 _
  non := by
    intro t ht
    simp only [mem_product] at ht
    exact Int.natCast_ne_zero.mpr (d.twoPos _ ht.2.1).ne'
  factor := by
    intro t ht u hu
    simp only [mem_product] at ht hu
    exact d.factors ht.2.1 hu.2.1 _ _ _ _
  colour := by
    intro t ht u hu
    simp only [mem_product] at ht hu
    exact d.colour ht.1 ht.2.1 hu.1 hu.2.1
  C := d.C
  Z := d.Z
  cnz := d.cnz
  smooth := d.smooth
  pos := d.pos

#print axioms retain
#print axioms colour
#print axioms packet
end Panel
end Gap287.G41.Double
