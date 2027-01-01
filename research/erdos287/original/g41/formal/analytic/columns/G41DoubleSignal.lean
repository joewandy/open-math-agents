import G41DoubleBlocks
import G41DoubleFilter
import G41DoubleDilation

/-! Exact retained expression. The unshared intersection and the common
short divisor are both small. In the dilated additive character the two
primitive short arguments are coprime. The prefactor and Fourier transform
continue to use the undilated period. -/
noncomputable section
namespace Gap287.G41.Double
open Finset MeasureTheory Erdos287 Erdos287.PairPrimeMoment Erdos287.RatioAverage
open scoped Classical SchwartzMap FourierTransform
attribute [local instance] lcmNeZero
set_option maxHeartbeats 1800000

structure Active (D : ℕ) (x y : Atom) (g l r : ℕ) : Prop where
  gp : 0 < g
  small : g ≤ D
  delt : delta x y ≤ D
  distinct : l ≠ r
  primitive : l.Coprime r
  compatible : Match x y (g*l) (g*r)

variable {D g l r : ℕ} {x y : Atom}

def Active.split (a : Active D x y g l r) : Split (g*l) (g*r) :=
  let f := fragments g l a.gp
  ⟨g,f.a,f.b,l,r,a.gp,by rw [Nat.gcd_mul_left,a.primitive.gcd_eq_one,mul_one],
    f.ab,f.disjoint,f.left,f.every _ a.primitive,rfl,rfl,a.primitive⟩

def activeClass (a : Active D x y g l r) := g * residue a.compatible

theorem Active.reduced (a : Active D x y g l r) :
    g.Coprime (period x y) ∧ Match x y l r :=
  ⟨(a.split.units a.compatible).1,a.split.compatible a.compatible⟩

theorem Active.intersection (a : Active D x y g l r)
    (e : x.s = y.s) (c : x.c ≡ y.c [MOD x.s]) :
    r ≡ l [MOD x.s] ∧ x.c*r ≡ y.c*l [MOD x.s*delta x y] :=
  ⟨matchClass e c a.reduced.2,by rw [← commonEq e]; exact a.reduced.2.2.2⟩

theorem Active.auxiliary (a : Active D x y g l r) (u : ℕ) :
    let f := fragments g l a.gp
    (Hit x u l ∧ Hit y u r ∧ u*l ≡ 0 [MOD f.a] ∧ u*r ≡ 0 [MOD f.b]) ↔
      u ≡ activeClass a [MOD g * period x y] :=
  a.split.phasesIff a.compatible u

def activeFrequency (a : Active D x y g l r) (w : Window) (h : ℤ) : ℂ :=
  letI : NeZero g := ⟨a.gp.ne'⟩
  (period x y:ℂ)⁻¹ * (𝓕 w.ψ) ((h:ℝ)/period x y) *
    ZMod.stdAddChar ((h : ZMod (g*period x y)) * (activeClass a : ZMod (g*period x y)))

theorem Active.frequency (a : Active D x y g l r) (w : Window) (h : ℤ) :
    freq w x y (g*l) (g*r) h = activeFrequency a w h :=
  a.split.frequency a.compatible w h

def signal (w : Window) (D : ℕ) (W : ℝ) (x y : Atom) (g l r : ℕ) : ℂ :=
  if a : Active D x y g l r then
    ∑ h ∈ DIPoisson.finiteFrequencies ⌊W⌋₊, if h = 0 then 0 else activeFrequency a w h
  else 0

theorem keptBlock (w : Window) (D : ℕ) (W : ℝ) (x y : Atom) (gp : 0 < g) (small : g ≤ D)
    (l r : ℕ) :
    (if l.Coprime r then kept w D W x y (g*l) (g*r) else 0) = signal w D W x y g l r := by
  by_cases p : l.Coprime r
  · rw [ite_eq_left p,keptIdentity,signal]
    have gd : Nat.gcd (g*l) (g*r) = g := by rw [Nat.gcd_mul_left,p.gcd_eq_one,mul_one]
    split
    · rename_i a
      have ne : g*l ≠ g*r := fun z => a.distinct (Nat.eq_of_mul_eq_mul_left gp z)
      apply sum_congr rfl
      intro h _
      by_cases h0 : h = 0 <;>
        simp [a.delt,ne,gd,small,a.compatible,h0,a.frequency]
    rename_i e
    apply sum_eq_zero
    intro h _
    exact ite_eq_right fun z => e ⟨gp,small,z.1,
      fun eq => z.2.1 (congrArg (g * ·) eq),p,z.2.2.2.1⟩
  rw [ite_eq_right p,signal,dite_eq_right (fun a : Active D x y g l r => p a.primitive)]

def moving (w : Window) (D N : ℕ) (W : ℝ) (β : ℕ → ℂ) (x y : Atom) :=
  ∑ g ∈ Icc 1 D, ∑ l ∈ Icc 1 (N/g), ∑ r ∈ Icc 1 (N/g),
    β (g*l) * star (β (g*r)) * signal w D W x y g l r

theorem movingEq (w : Window) (D N : ℕ) (W : ℝ) (β : ℕ → ℂ) (x y : Atom) :
    remaining w D N W β x y = moving w D N W β x y := by
  let A (m n : ℕ) := β m * star (β n) * kept w D W x y m n
  have drop (m n : ℕ) (e : D < Nat.gcd m n) : A m n = 0 := by
    have b : bad D x y m n := Or.inr (Or.inr e)
    unfold A
    rw [kept,ite_eq_left b,mul_zero]
  apply (byGcd N D A drop).trans
  apply sum_congr rfl
  intro g hg
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro r _
  obtain ⟨gp,sm⟩ := mem_Icc.mp hg
  rw [← keptBlock w D W x y gp sm l r,mul_ite,mul_zero]

#print axioms Active.auxiliary
#print axioms Active.intersection
#print axioms Active.frequency
#print axioms movingEq
end Gap287.G41.Double
