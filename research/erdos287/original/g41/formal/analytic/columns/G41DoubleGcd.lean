import G41DoubleFreeze

/-! The canonical gcd factors of two ordered product labels. -/
noncomputable section
namespace Gap287.G41.Double
open Gap287.G41.Projection
open scoped Classical
set_option maxHeartbeats 2400000

theorem intCoprime {m n : ℕ} (h : m.Coprime n) : IsCoprime (m:ℤ) (n:ℤ) := by
  rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast]
  exact h

theorem splitCoprime {p : Base} {i j : Row} {s : Projection.Split}
    (e : Factors s i j) (h : IsCoprime (p.Δ*i.a₁*j.a₁) (i.a₂*j.a₂)) :
    IsCoprime (s.U p) s.V := by
  have a : p.Δ*i.a₁*j.a₁ = s.U p * s.g₁ := by
    rw [e.a₁,e.a₁']
    unfold Projection.Split.U
    ring
  have b : i.a₂*j.a₂ = s.V * s.g₂ := by
    rw [e.a₂,e.a₂']
    unfold Projection.Split.V
    ring
  rw [a,b] at h
  exact h.of_mul_left_left.of_mul_right_left

def gcdParts (x y u v : ℕ) : Projection.Split where
  g₁ := Nat.gcd x u
  g₂ := Nat.gcd y v
  e₁ := (x / Nat.gcd x u:ℕ)
  e₂ := (y / Nat.gcd y v:ℕ)
  f₁ := (u / Nat.gcd x u:ℕ)
  f₂ := (v / Nat.gcd y v:ℕ)

theorem partsSpec {x y u v : ℕ} {r s : Row} (yp : 0 < y) (vp : 0 < v)
    (x₀ : r.a₁ = x) (y₀ : r.a₂ = y) (u₀ : s.a₁ = u) (v₀ : s.a₂ = v) :
    Factors (gcdParts x y u v) r s := by
  have u₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left x u)
  have u₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_left y v)
  have v₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_right x u)
  have v₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right y v)
  have m : y / Nat.gcd y v ≠ 0 := by
    intro e
    rw [e,mul_zero] at u₂
    exact yp.ne' u₂.symm
  have n : v / Nat.gcd y v ≠ 0 := by
    intro e
    rw [e,mul_zero] at v₂
    exact vp.ne' v₂.symm
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [x₀]; exact (congrArg (fun x : ℕ => (x:ℤ)) u₁.symm).trans (Nat.cast_mul _ _)
  · rw [y₀]; exact (congrArg (fun x : ℕ => (x:ℤ)) u₂.symm).trans (Nat.cast_mul _ _)
  · rw [u₀]; exact (congrArg (fun x : ℕ => (x:ℤ)) v₁.symm).trans (Nat.cast_mul _ _)
  · rw [v₀]; exact (congrArg (fun x : ℕ => (x:ℤ)) v₂.symm).trans (Nat.cast_mul _ _)
  · exact Int.natCast_ne_zero.mpr m
  exact Int.natCast_ne_zero.mpr n

#print axioms partsSpec
#print axioms splitCoprime
end Gap287.G41.Double
