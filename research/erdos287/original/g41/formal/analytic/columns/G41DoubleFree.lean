import G41DoubleWave

/-! The determinant phase on unrestricted c,z. Individual inverses
need no shared exterior data and use a canonical representative. -/
noncomputable section
namespace Gap287.G41.Double
open Gap287.G41.Projection
open scoped Classical
set_option maxHeartbeats 2400000


def jointPhase (p : Base) (r r' : Row) (s : Projection.Split) (c z : ℤ) : ℚ :=
  ((p.α*p.t*s.det r r'*chooseResidue (s.U p*z) (s.V*c) 1:ℤ):ℚ)/(s.V*c:ℤ)

def jointWave (p : Base) (r r' : Row) (s : Projection.Split) : ℚ :=
  jointPhase p r r' s p.c p.z

theorem inverseComparison {a m x y : ℤ}
    (h : a*x ≡ 1 [ZMOD m]) (k : a*y ≡ 1 [ZMOD m]) : x ≡ y [ZMOD m] := by
  have u := h.mul_right y
  have v := k.mul_right x
  rw [one_mul] at u v
  rw [mul_right_comm] at v
  exact v.symm.trans u

theorem commonInverse {a m i : ℤ} (h : a*i ≡ 1 [ZMOD m]) : IsCoprime a m := by
  obtain ⟨x,hx⟩ := Int.modEq_iff_dvd.mp h
  exact ⟨i,x,by linear_combination -hx⟩

theorem freePairWave {p : Base} {r r' : Row} {s : Projection.Split} {I I' c z : ℤ}
    (f : Factors s r r') (hc : IsCoprime (s.U p) s.V)
    (non : r.a₂*c ≠ 0)
    (hi : p.Δ*r.a₁*z*I ≡ 1 [ZMOD r.a₂*c])
    (hi' : p.Δ*r'.a₁*z*I' ≡ 1 [ZMOD r'.a₂*c]) :
    wave (Bridge.inner p r c I-Bridge.inner p r' c I') =
      wave (jointPhase p r r' s c z) := by
  have nz : s.V*c ≠ 0 := by
    rw [show s.V = r.a₂*s.f₂ by rw [f.a₂]; rfl,mul_right_comm]
    exact mul_ne_zero non f.f₂
  obtain ⟨Z,hz,hs⟩ := Bridge.enlarged f hc nz hi hi'
  have e := inverseComparison hz (chooseSpec (commonInverse hz) 1)
  rw [waveSame hs,jointPhase]
  exact waveSame (sameDiv nz (e.mul_left _))


theorem pairWave {p : Base} {r r' : Row} {s : Projection.Split} {I I' : ℤ}
    (f : Factors s r r') (hc : IsCoprime (s.U p) s.V)
    (non : r.a₂*p.c ≠ 0)
    (hi : p.Δ*r.a₁*p.z*I ≡ 1 [ZMOD r.a₂*p.c])
    (hi' : p.Δ*r'.a₁*p.z*I' ≡ 1 [ZMOD r'.a₂*p.c]) :
    wave (Bridge.inner p r p.c I-Bridge.inner p r' p.c I') =
      wave (jointWave p r r' s) :=
  freePairWave f hc non hi hi'

#print axioms pairWave
theorem starWave (x : ℚ) : star (wave x) = wave (-x) := by
  rw [wave,wave,Complex.star_def,← Complex.exp_conj,map_mul,Complex.conj_I,
    Complex.conj_ofReal,Rat.cast_neg,mul_neg,Complex.ofReal_neg,neg_mul,mul_neg]

theorem diffWave (x y : ℚ) : wave x * star (wave y) = wave (x-y) := by
  rw [sub_eq_add_neg,waveAdd,starWave]


end Gap287.G41.Double
