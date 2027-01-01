import G41DoubleStripped

/-! Feed the actual congruences into both Shared and Legal. The original
targets at the moving intersection are allowed to differ. -/
noncomputable section
namespace Gap287.G41.Double
open Gap287.G41.Projection
open scoped Classical
set_option maxHeartbeats 2400000

variable {D g l r : ℕ} {x y : Atom} {α : ℤ}
namespace Stripped
variable (z : Stripped x y α) (a : Active D x y g l r)

/-- Exterior fields before computing the three correction coefficients.
Only the common, fixed and auxiliary data and the two reduced short indices
are used. -/
def parameters : Base where
  n := l
  m := r
  s := z.s
  q := z.q
  Δ := delta x y
  d₁ := z.d₁ * extra₁ a
  d₂ := z.d₂ * extra₂ a
  b₁ := z.b₁
  b₂ := z.b₂
  α := α
  β := merged x.c z.firstMod (extra₁ a)
  γ := merged y.c z.d₂ (extra₂ a)
  t := ((l:ℤ)-r)/x.s
  j := 0
  C₁ := 0
  C₂ := 0
  I := 0

def row (h : ℤ) : Row where
  a₁ := z.a₁
  a₂ := z.a₂
  h := h
  x := activeClass a
  J := 0
  k := 0

theorem Pvalue :
    (z.parameters a).P = ((z.firstMod * extra₁ a:ℕ):ℤ) := by
  simp only [parameters,Base.P,firstMod,Nat.cast_mul]
  ring

theorem secondValue :
    (z.parameters a).d₂ = ((z.d₂ * extra₂ a:ℕ):ℤ) := by
  simp only [parameters,Nat.cast_mul]

theorem leftValue (h : ℤ) :
    (z.parameters a).S * A (z.parameters a) (z.row a h) = ((x.q * extra₁ a:ℕ):ℤ) := by
  rw [Unfrozen.X,z.Pvalue,z.first]
  simp only [parameters,row,leftMain,Nat.cast_mul]
  ring

theorem rightValue (h : ℤ) :
    B (z.parameters a) (z.row a h) = ((z.other * extra₂ a:ℕ):ℤ) := by
  rw [Unfrozen.Y,z.secondValue]
  simp only [parameters,row,rightMain,other,Nat.cast_mul]
  ring

theorem level (h : ℤ) :
    L (z.parameters a) (z.row a h) = ((g * period x y:ℕ):ℤ) := by
  rw [L,z.leftValue,z.rightValue,z.total]
  rw [← Nat.cast_mul,show x.q * extra₁ a * (z.other*extra₂ a) = g * (x.q*z.other) by
    calc
      _ = (extra₁ a * extra₂ a)*(x.q*z.other) := by ring
      _ = _ := by rw [addExtras]]

theorem shift : (z.parameters a).n - (z.parameters a).m =
    (z.parameters a).S * (z.parameters a).t := by
  have h := (a.intersection z.same z.agree).1
  have dv : (x.s:ℤ) ∣ (l:ℤ)-r := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr h)
  have s : (z.parameters a).S = (x.s:ℤ) := by
    rw [z.shared,Nat.cast_mul]
    rfl
  rw [s]
  exact (Int.mul_ediv_cancel' dv).symm

theorem raw (lp : 0 < l) (h : ℤ) : Unfrozen (z.parameters a) (z.row a h) := by
  refine ⟨z.shift a,?_,?_,?_,?_,?_,?_,intCoprime a.primitive,?_,?_,?_,?_⟩
  · rw [z.level]
    change ((g * period x y:ℕ):ℤ)*(l:ℤ) ≠ 0
    have := a.gp
    have := periodPos x y
    positivity
  · rw [z.Pvalue]
    simpa only [leftMain,Nat.cast_mul,parameters,row] using intCoprime (z.clearL a)
  · rw [z.secondValue]
    simpa only [rightMain,Nat.cast_mul,parameters,row] using intCoprime (z.clearR a)
  · rw [z.leftValue,z.rightValue]
    exact intCoprime (z.cross a)
  · rw [z.leftValue]
    exact intCoprime (unitL a)
  · rw [z.rightValue]
    exact intCoprime (z.unitR a)
  · have dv : z.leftMain ∣ x.q := by rw [z.first]; exact dvd_mul_right _ _
    have v := (leftClass a).of_dvd (Int.natCast_dvd_natCast.mpr dv)
    simpa only [parameters,row,leftMain,Nat.cast_mul] using v.trans z.target₁
  · have dv : z.rightMain ∣ y.q := (show z.rightMain ∣ z.other from
      dvd_mul_right _ _).trans z.remaining
    have v := (rightClass a).of_dvd (Int.natCast_dvd_natCast.mpr dv)
    simpa only [parameters,row,rightMain,Nat.cast_mul] using v.trans z.target₂
  · rw [z.Pvalue]
    exact z.auxL a
  rw [z.secondValue]
  exact z.auxR a

def index (h : ℤ) := frozen (z.parameters a) (z.row a h)
def base (h : ℤ) := corrected (z.parameters a) (z.index a h)
def line (h : ℤ) := projectedRow (z.parameters a) (z.row a h) (z.index a h)
def pivot (h : ℤ) := innerInverse (z.parameters a) (z.row a h)

theorem indexBound (h : ℤ) : 0 ≤ z.index a h ∧ z.index a h < (z.parameters a).R := by
  have p : 0 < L (z.parameters a) (z.row a h) := by
    rw [z.level]
    exact_mod_cast Nat.mul_pos a.gp (periodPos x y)
  have nz : (z.parameters a).R ≠ 0 := by
    intro e
    have u : L (z.parameters a) (z.row a h) =
        (z.parameters a).R*(z.parameters a).Y*(z.row a h).a := by
      unfold L Base.R Base.P Base.S A B Base.Y Row.a
      ring
    rw [u,e,zero_mul,zero_mul] at p
    exact p.false
  have q : 0 ≤ (z.parameters a).R := by
    unfold Base.R Base.P parameters
    positivity
  exact chooseBounds _ _ _ (lt_of_le_of_ne q (Ne.symm nz))

theorem supplied (lp : 0 < l) (h : ℤ) :
    Shared (z.base a h) ∧ Legal (z.base a h) (z.line a h) ∧
    (z.base a h).Δ*(z.line a h).a₁*(z.base a h).z*(z.pivot a h) ≡ 1
      [ZMOD (z.line a h).a₂*(z.base a h).c] := by
  have u := z.raw a lp h
  exact ⟨u.shared _,u.legal u.frozenSpec,chooseSpec u.inner 1⟩

theorem phase (lp : 0 < l) (h : ℤ) :
    Same (input (z.parameters a) (z.row a h))
      (outside (z.base a h) + Bridge.inner (z.base a h) (z.line a h)
        (z.base a h).c (z.pivot a h)) :=
  (z.raw a lp h).phase (z.raw a lp h).frozenSpec

#print axioms level
#print axioms supplied
#print axioms phase
end Stripped
end Gap287.G41.Double
