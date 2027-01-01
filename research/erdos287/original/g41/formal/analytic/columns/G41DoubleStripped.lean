import G41DoubleSignal
import G41DoubleGcd

/-! Stripped common intersection and the dilated auxiliary factors. We
require squarefreeness only of the original period. Neither fragment of
the short gcd is assumed squarefree. -/
noncomputable section
namespace Gap287.G41.Double
open Gap287.G41.Projection
open scoped Classical
set_option maxHeartbeats 2400000

variable {D g l r : ℕ} {x y : Atom} {α : ℤ}

/-- Append a zero target on f to the original class modulo q. -/
def merged (v q f : ℕ) : ℤ :=
  (f:ℤ)*chooseResidue f q (v%q)

theorem mergedHit {v q f m : ℕ} (co : q.Coprime f)
    (a : m ≡ v [MOD q]) (b : m ≡ 0 [MOD f]) :
    (m:ℤ) ≡ merged v q f [ZMOD ((q*f:ℕ):ℤ)] := by
  have c := (intCoprime co)
  rw [Nat.cast_mul,← Int.modEq_and_modEq_iff_modEq_mul (Int.isCoprime_iff_nat_coprime.mp c)]
  have t : v % q ≡ v [MOD q] := Nat.mod_mod v q
  constructor
  · exact (Int.natCast_modEq_iff.mpr (a.trans t.symm)).trans
      (chooseSpec c.symm (v%q)).symm
  have z : merged v q f ≡ 0 [ZMOD f] := by simp [merged,Int.ModEq]
  exact (show (m:ℤ) ≡ (0:ℤ) [ZMOD f] by simpa using Int.natCast_modEq_iff.mpr b).trans z.symm

/-- An ordered choice of stripped factors on each copy. The signed
default target is prescribed only on the remaining main moduli. -/
structure Stripped (x y : Atom) (α : ℤ) where
  s : ℕ
  q : ℕ
  a₁ : ℕ
  a₂ : ℕ
  b₁ : ℕ
  b₂ : ℕ
  d₁ : ℕ
  d₂ : ℕ
  shared : x.s = s*q
  same : x.s = y.s
  agree : x.c ≡ y.c [MOD x.s]
  left : x.r = delta x y * (a₁*b₁*d₁)
  right : y.r = delta x y * (a₂*b₂*d₂)
  squarefree : Squarefree (period x y)
  target₁ : (x.c:ℤ) ≡ α [ZMOD ((s*b₁*a₁:ℕ):ℤ)]
  target₂ : (y.c:ℤ) ≡ α [ZMOD ((b₂*a₂:ℕ):ℤ)]

namespace Stripped
variable (z : Stripped x y α)

def leftMain := z.s*z.b₁*z.a₁
def rightMain := z.b₂*z.a₂
def firstMod := z.q*delta x y*z.d₁
def other := z.rightMain*z.d₂

theorem first : x.q = z.leftMain*z.firstMod := by
  rw [Atom.q,z.shared,z.left]
  unfold leftMain firstMod
  ring

theorem second : y.q = z.s*z.q*delta x y*z.other := by
  rw [Atom.q,← z.same,z.shared,z.right]
  unfold other rightMain
  ring

theorem total : period x y = x.q*z.other := by
  apply Nat.eq_of_mul_eq_mul_right (deltaPos x y)
  rw [periodEq z.same,z.right]
  unfold Atom.q other rightMain
  ring

theorem remaining : z.other ∣ y.q := by rw [z.second]; exact dvd_mul_left _ _

theorem original : x.q.Coprime z.other :=
  Nat.coprime_of_squarefree_mul (z.total ▸ z.squarefree)

theorem originalLeft : z.leftMain.Coprime z.firstMod := by
  have v := (Nat.squarefree_mul_iff.mp (z.total ▸ z.squarefree)).2.1
  rw [z.first] at v
  exact Nat.coprime_of_squarefree_mul v

theorem originalRight : z.rightMain.Coprime z.d₂ :=
  Nat.coprime_of_squarefree_mul (Nat.squarefree_mul_iff.mp (z.total ▸ z.squarefree)).2.2

variable (a : Active D x y g l r)

def extra₁ := (fragments g l a.gp).a
def extra₂ := (fragments g l a.gp).b

theorem addExtras : extra₁ a * extra₂ a = g := (fragments g l a.gp).ab

theorem coprime₁ : (extra₁ a).Coprime (period x y) :=
  a.reduced.1.of_dvd_left ((dvd_mul_right _ (extra₂ a)).trans (dvd_of_eq (addExtras a)))

theorem coprime₂ : (extra₂ a).Coprime (period x y) :=
  a.reduced.1.of_dvd_left ((dvd_mul_left _ (extra₁ a)).trans (dvd_of_eq (addExtras a)))

theorem firstExtra : x.q.Coprime (extra₁ a) :=
  (coprime₁ a).symm.of_dvd_left (Nat.dvd_lcm_left _ _)

theorem otherExtra : z.other.Coprime (extra₂ a) :=
  (coprime₂ a).symm.of_dvd_left (z.remaining.trans (Nat.dvd_lcm_right _ _))

theorem cross : (x.q * extra₁ a).Coprime (z.other * extra₂ a) := by
  have p : x.q.Coprime (extra₂ a) := (coprime₂ a).symm.of_dvd_left (Nat.dvd_lcm_left _ _)
  have q : (extra₁ a).Coprime z.other := (coprime₁ a).of_dvd_right
    (z.remaining.trans (Nat.dvd_lcm_right _ _))
  exact Nat.coprime_mul_iff_left.mpr
    ⟨Nat.coprime_mul_iff_right.mpr ⟨z.original,p⟩,
      Nat.coprime_mul_iff_right.mpr ⟨q,(fragments g l a.gp).disjoint⟩⟩

theorem unitL : l.Coprime (x.q * extra₁ a) :=
  Nat.coprime_mul_iff_right.mpr ⟨a.reduced.2.1,(fragments g l a.gp).left.symm⟩

theorem unitR : r.Coprime (z.other * extra₂ a) :=
  Nat.coprime_mul_iff_right.mpr ⟨a.reduced.2.2.1.of_dvd_right z.remaining,
    ((fragments g l a.gp).every _ a.primitive).symm⟩

theorem clearL : z.leftMain.Coprime (z.firstMod * extra₁ a) :=
  Nat.coprime_mul_iff_right.mpr ⟨z.originalLeft,
    (firstExtra a).of_dvd_left (by rw [z.first]; exact dvd_mul_right _ _)⟩

theorem clearR : z.rightMain.Coprime (z.d₂ * extra₂ a) :=
  Nat.coprime_mul_iff_right.mpr ⟨z.originalRight,
    (z.otherExtra a).of_dvd_left (dvd_mul_right _ _)⟩

theorem originalPhases :
    Hit x (activeClass a) l ∧ Hit y (activeClass a) r ∧
      activeClass a*l ≡ 0 [MOD extra₁ a] ∧ activeClass a*r ≡ 0 [MOD extra₂ a] :=
  (a.auxiliary (activeClass a)).mpr (Nat.ModEq.refl _)

theorem leftClass : ((l:ℤ)*(activeClass a:ℤ)) ≡ (x.c:ℤ) [ZMOD x.q] := by
  rw [mul_comm,← Nat.cast_mul]
  exact Int.natCast_modEq_iff.mpr (originalPhases a).1

theorem rightClass : ((r:ℤ)*(activeClass a:ℤ)) ≡ (y.c:ℤ) [ZMOD y.q] := by
  rw [mul_comm,← Nat.cast_mul]
  exact Int.natCast_modEq_iff.mpr (originalPhases a).2.1

theorem auxL : (l:ℤ)*(activeClass a:ℤ) ≡ merged x.c z.firstMod (extra₁ a)
    [ZMOD ((z.firstMod * extra₁ a:ℕ):ℤ)] := by
  have p : z.firstMod ∣ x.q := by rw [z.first]; exact dvd_mul_left _ _
  rw [mul_comm (l:ℤ),← Nat.cast_mul]
  exact mergedHit ((firstExtra a).of_dvd_left p) (Nat.ModEq.of_dvd p (originalPhases a).1)
    (originalPhases a).2.2.1

theorem auxR : (r:ℤ)*(activeClass a:ℤ) ≡ merged y.c z.d₂ (extra₂ a)
    [ZMOD ((z.d₂ * extra₂ a:ℕ):ℤ)] := by
  have p := (show z.d₂ ∣ z.other from dvd_mul_left _ _).trans z.remaining
  rw [mul_comm (r:ℤ),← Nat.cast_mul]
  exact mergedHit ((z.otherExtra a).of_dvd_left (dvd_mul_left _ _))
    (Nat.ModEq.of_dvd p (originalPhases a).2.1) (originalPhases a).2.2.2

#print axioms cross
#print axioms auxL
#print axioms auxR
end Stripped
end Gap287.G41.Double
