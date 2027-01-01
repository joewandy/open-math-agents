import G41DoubleRestore

/-! Interface for raw short rectangles with a fixed class and a varying
coprimality test. Truncation is made on the short coefficients themselves. -/
noncomputable section
namespace Gap287.G41.Double
open Finset MeasureTheory Erdos287 Erdos287.PairPrimeMoment Erdos287.RatioAverage
open scoped Classical SchwartzMap FourierTransform
attribute [local instance] lcmNeZero
set_option maxHeartbeats 1800000

open _root_.BombieriVinogradov.VaughanMeanValue

def truncate (B : ℝ) (γ : ℕ → ℂ) (m : ℕ) := if ‖γ m‖ ≤ B then γ m else 0

def moment (N p : ℕ) (γ : ℕ → ℂ) := ∑ n ∈ Icc 1 N, ‖γ n‖^p

variable {N Rc H F U : ℕ} {P B K V : ℝ} {γ : ℕ → ℂ}

theorem truncateLe (B : ℝ) (γ : ℕ → ℂ) (m : ℕ) :
    ‖truncate B γ m‖ ≤ ‖γ m‖ := by
  unfold truncate
  split_ifs
  · exact le_rfl
  rw [norm_zero]
  exact norm_nonneg _

theorem truncateMax (bp : 0 ≤ B) (γ : ℕ → ℂ) (m : ℕ) :
    ‖truncate B γ m‖ ≤ B := by
  unfold truncate
  split_ifs with h
  · exact h
  rw [norm_zero]
  exact bp

theorem snorm_of_second (pp : 0 ≤ P) (h : moment N 2 γ ≤ P^2*N) :
    snorm N γ ≤ P*Real.sqrt N := by
  apply (Real.sqrt_le_sqrt h).trans_eq
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq pp]

theorem cutMoment (bp : 0 < B) (pp : 0 ≤ P) (h : moment N 4 γ ≤ P^2*N) :
    snorm N (truncate B γ - γ) ≤ (P/B)*Real.sqrt N := by
  apply snorm_of_second (by positivity)
  rw [div_pow,div_mul_eq_mul_div]
  apply le_trans _ (div_le_div_of_nonneg_right h (sq_nonneg _))
  unfold moment
  rw [sum_div]
  apply sum_le_sum
  intro n _
  simp only [Pi.sub_apply,truncate]
  split_ifs with e
  · rw [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    positivity
  rw [zero_sub,norm_neg,le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ bp.le (lt_of_not_ge e).le _)
    (sq_nonneg _)).trans_eq (by ring)

theorem Short.fromPrefix (pp : 1 ≤ P) (bp : 0 < B) (_kp : 0 ≤ K) (kn : K ≤ N)
    (vp : 0 ≤ V) (np : 1 ≤ N) (rc : 1 ≤ Rc) (rh : Rc ≤ H)
    (hn : H ≤ N) (lg : 1+Real.log H ≤ P)
    (a : ℕ → ℕ → ℂ)
    (mask : ∀ A n, (if n.Coprime A then a 1 n else 0) = a A n)
    (mass : moment N 2 (a 1) ≤ P^2*N) (four : moment N 4 (a 1) ≤ P^2*N)
    (hprefix : ∀ (q : ℕ) [NeZero q], q ≤ Rc → q.Coprime F →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ∀ A d : ℕ, 1 ≤ A → 1 ≤ d →
        ‖∑ n ∈ Icc 1 N, (if n.Coprime d then a A n else 0)*χ n‖ ≤
          (K*(A.divisors.card:ℝ)^2*V) * (d.divisors.card:ℝ)^2) :
    Short F Rc H U N P B (P/B) (P^4*V) (truncate B (a 1)) (a 1) := by
  have p := zero_le_one.trans pp
  refine ⟨pp,bp.le,by positivity,by positivity,np,rc,rh,hn,lg,
    fun n _ => truncateMax bp.le _ n,fun n _ => truncateLe _ _ n,
    snorm_of_second p mass,cutMoment bp p four,?_⟩
  intro A hA q _ qR qF χ hχ d hd td
  obtain ⟨ra,ta⟩ := mem_filter.mp hA
  have eq : coprimeCoefficient A (a 1) = a A := funext (mask A)
  rw [eq]
  apply (hprefix q qR qF χ hχ A d (mem_Icc.mp ra).1 (mem_Icc.mp hd).1).trans
  calc
    _ ≤ ((N:ℝ)*P^2*V)*P^2 := by gcongr
    _ = _ := by ring

#print axioms cutMoment
#print axioms Short.fromPrefix
end Gap287.G41.Double
