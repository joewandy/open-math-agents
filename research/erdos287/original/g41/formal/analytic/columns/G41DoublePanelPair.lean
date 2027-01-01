import G41DoublePanel

/-! Recover the full integer determinant and its exact denominator on
a product of two independent labelled arrays. -/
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

def diff (i : A) (j : B) (i' : A) (j' : B) (h h' : ℤ) :=
  h*(d.x i' j':ℤ)-h'*(d.x i j:ℤ)

def divBy (i : A) (j : B) (i' : A) (j' : B) :=
  d.p.d₁*d.p.d₂*(Nat.gcd (d.x i j) (d.x i' j'):ℤ)

def reduced (i : A) (j : B) (i' : A) (j' : B) (h h' : ℤ) :=
  d.diff i j i' j' h h'/d.divBy i j i' j'

def u (i i' : A) : ℤ := d.p.Δ * (Nat.lcm (d.one i) (d.one i'):ℤ)
def v (j j' : B) : ℤ := (Nat.lcm (d.two j) (d.two j'):ℤ)

theorem auxNZ : d.p.d₁*d.p.d₂ ≠ 0 := by
  intro e
  have q := d.positive
  rw [Base.R,Base.P,mul_assoc _ d.p.d₁,e,mul_zero] at q
  exact lt_irrefl _ q

theorem divNZ (hi : i ∈ d.left) (hj : j ∈ d.right) (i' : A) (j' : B) :
    d.divBy i j i' j' ≠ 0 :=
  mul_ne_zero d.auxNZ (Int.natCast_ne_zero.mpr (Nat.gcd_pos_of_pos_left _
    (Nat.mul_pos (d.onePos i hi) (d.twoPos j hj))).ne')

theorem slot (hi : i ∈ d.left) (hj : j ∈ d.right) (hh : h ∈ frequencies W) :
    (i,j,h) ∈ (d.packet W).slots :=
  mem_product.mpr ⟨hi,mem_product.mpr ⟨hj,hh⟩⟩

theorem commonPos (hi : i ∈ d.left) (hj : j ∈ d.right) (i' : A) (j' : B) :
    0 < (d.split i j i' j').G :=
  mul_pos (Int.natCast_pos.mpr (Nat.gcd_pos_of_pos_left (d.one i') (d.onePos i hi)))
    (Int.natCast_pos.mpr (Nat.gcd_pos_of_pos_left (d.two j') (d.twoPos j hj)))

theorem common (hi : i ∈ d.left) (hj : j ∈ d.right)
    (hi' : i' ∈ d.left) (hj' : j' ∈ d.right) :
    (d.split i j i' j').G = (Nat.gcd (d.x i j) (d.x i' j'):ℤ) := by
  have f := d.factors hj hj' i i' 0 0
  have e : (d.row i j 0).a.gcd (d.row i' j' 0).a = (d.split i j i' j').G.natAbs := by
    apply commonFactor f
    · exact intCoprime (Nat.coprime_div_gcd_div_gcd
        (Nat.gcd_pos_of_pos_left (d.one i') (d.onePos i hi)))
    · exact intCoprime (Nat.coprime_div_gcd_div_gcd
        (Nat.gcd_pos_of_pos_left (d.two j') (d.twoPos j hj)))
    · have a : IsCoprime (d.row i j 0).a₁ (d.row i' j' 0).a₂ :=
        intCoprime (d.cross i hi j' hj')
      rw [f.a₁,f.a₂'] at a
      exact a.of_mul_left_right.of_mul_right_right
    have a : IsCoprime (d.row i j 0).a₂ (d.row i' j' 0).a₁ :=
      (intCoprime (d.cross i' hi' j hj)).symm
    rw [f.a₂,f.a₁'] at a
    exact a.of_mul_left_right.of_mul_right_right
  rw [d.actual,d.actual,Int.gcd_eq_natAbs,Int.natAbs_natCast,Int.natAbs_natCast] at e
  rw [e,Int.natCast_natAbs,abs_of_pos (d.commonPos hi hj _ _)]

theorem lcmProduct {a : ℕ} (pa : 0 < a) (b : ℕ) :
    ((a.gcd b:ℤ)*((a/a.gcd b:ℕ):ℤ)*((b/a.gcd b:ℕ):ℤ)) = (a.lcm b:ℤ) := by
  rw [← Nat.cast_mul,← Nat.cast_mul]
  congr 1
  apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left b pa)
  rw [Nat.gcd_mul_lcm,Nat.mul_div_cancel' (Nat.gcd_dvd_left a b),
    mul_left_comm,Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)]

theorem uEq (hi : i ∈ d.left) (j : B) (i' : A) (j' : B) :
    (d.split i j i' j').U d.p = d.u i i' := by
  rw [Projection.Split.U,mul_assoc d.p.Δ,mul_assoc d.p.Δ]
  exact congrArg (d.p.Δ * ·) (lcmProduct (d.onePos i hi) (d.one i'))

theorem vEq (hj : j ∈ d.right) (i i' : A) (j' : B) :
    (d.split i j i' j').V = d.v j j' :=
  lcmProduct (d.twoPos j hj) (d.two j')

theorem coprime (hi : i ∈ d.left) (hj : j ∈ d.right)
    (hi' : i' ∈ d.left) (hj' : j' ∈ d.right) :
    IsCoprime (d.u i i') (d.v j j') := by
  have t := d.colour hi hj hi' hj'
  rwa [d.uEq hi,d.vEq hj] at t

theorem pair (hi : i ∈ d.left) (hj : j ∈ d.right) (hh : h ∈ frequencies W)
    (hi' : i' ∈ d.left) (hj' : j' ∈ d.right) (hh' : h' ∈ frequencies W)
    (e : d.p.R ∣ d.diff i j i' j' h h') :
    (d.split i j i' j').det (d.row i j h) (d.row i' j' h') =
      d.reduced i j i' j' h h' ∧
    d.p.q*d.p.Δ ∣ d.reduced i j i' j' h h' ∧
    d.divBy i j i' j' ∣ d.diff i j i' j' h h' := by
  have t : (d.packet W).diff (i,j,h) (i',j',h') = d.diff i j i' j' h h' := by
    change h*(d.row i' j' h').a-h'*(d.row i j h).a = _
    rw [d.actual,d.actual,diff]
  have eq := (d.packet W).quotient (d.slot hi hj hh) (d.slot hi' hj' hh')
    (show d.p.R ∣ (d.packet W).diff (i,j,h) (i',j',h') by rwa [t])
  let b := (d.split i j i' j').det (d.row i j h) (d.row i' j' h')
  have f : d.diff i j i' j' h h' = d.divBy i j i' j' * b := by
    rw [← t,divBy,← d.common hi hj hi' hj']
    exact eq.1
  have q : d.reduced i j i' j' h h' = b := by
    rw [reduced,f,Int.mul_ediv_cancel_left _ (d.divNZ hi hj i' j')]
  exact ⟨q.symm,q.symm ▸ (show d.p.q*d.p.Δ ∣ b from eq.2.1),b,f⟩

#print axioms common
#print axioms coprime
#print axioms pair
end Panel
end Gap287.G41.Double
