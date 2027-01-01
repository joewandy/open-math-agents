import G41DoubleAllow

/-! Scalar condition for complete signed determinant sums. The long
scale cancels and the desired price is given explicitly in the remaining
exterior parameters. -/
noncomputable section
namespace Gap287.G41.Double
open Real
set_option maxHeartbeats 1800000

def outsideCost (M P S R B K X : ℝ) (D : ℕ) :=
  K * B^2 * ((M*D/(S*R^2))*X) * P

def panelCharge (P B X Q Y L V K A T Z : ℝ) (D : ℕ) :=
  32*P^3*B^6*X*Q*Y*L*V*K^2*A^2*(D:ℝ)^3*(1+log D)*T*Z^2

theorem pay {P B X Q Y L V K A T Z R M S : ℝ} {D N : ℕ}
    (bp : 0 < B) (zp : 0 < Z) (sp : 0 < S) (rp : 0 < R)
    (price : panelCharge P B X Q Y L V K A T Z D ≤ R^4*(N:ℝ)^2) :
    (2*P*(X*(Q*D*Y))*(N:ℝ)^2*(1+log D)) *
      (L*V*outsideCost M P S R B K A D ^ 2 * T) ≤
        ((M*(N:ℝ)^2/S) * (1/(4*B)) / Z)^2 := by
  have v : 0 < (4*S*B*Z*R^2)^2 := by positivity
  apply le_of_mul_le_mul_right _ v
  calc
    _ = (M^2*(N:ℝ)^2)*panelCharge P B X Q Y L V K A T Z D := by
      unfold outsideCost panelCharge
      field_simp
      ring
    _ ≤ (M^2*(N:ℝ)^2)*(R^4*(N:ℝ)^2) :=
      mul_le_mul_of_nonneg_left price (by positivity)
    _ = _ := by
      field_simp

#print axioms pay
end Gap287.G41.Double
