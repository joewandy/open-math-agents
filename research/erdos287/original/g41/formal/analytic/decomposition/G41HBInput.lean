import G41HBWindowBounds
import G41HBPrimeFixed

/-! Full short weights for the two actual windows. An arbitrary positive
coprimality mask is allowed in addition to the complementary factor from
inducing a character. The constants are chosen to match the first square. -/
noncomputable section
namespace Gap287.G41.HB.Windows
open Finset Real Separate
open scoped Classical
set_option maxHeartbeats 2600000

variable {F k j M U L N : ℕ} {x V t : ℝ} {b : Box x j} {a : ZMod F}

structure Input (x : ℝ) (a : ZMod F) (N : ℕ) (β : ℕ → ℕ → ℂ) : Prop where
  unit : IsUnit a
  real : ∀ n, ((β 1 n).re:ℂ) = β 1 n
  spread : Spread x N (β 1)
  fixed : ∀ n, β 1 n ≠ 0 → (n:ZMod F) = a
  mask : ∀ D n, (if n.Coprime D then β 1 n else 0) = β D n
  moments : ∀ p : ℕ, 1 ≤ p → p ≤ 4 →
    (∑ n ∈ Icc 1 N, ‖β 1 n‖^p) ≤
      (2+log x)^(8*p) * ((N:ℝ) * (1+log (256*x))^(2^(8*p):ℕ))
  signed : ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ exp ((log x)^(0.1:ℝ)) → q.Coprime F →
    ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ A d : ℕ, 1 ≤ A → 1 ≤ d →
      ‖∑ n ∈ Icc 1 N, (if n.Coprime d then β A n else 0)*χ n‖ ≤
        ((N:ℝ)*(A.divisors.card:ℝ)^2*exp (-((log x)^(0.15:ℝ)))) * (d.divisors.card:ℝ)^2

theorem fixedSize {c : ℕ} (s : Center.Scale k V x F c) :
    (F:ℝ) ≤ exp ((log x)^(0.1:ℝ)) := by
  apply s.fs.trans
  apply exp_le_exp.mpr
  apply (rpow_le_rpow (zero_le_one.trans s.height.vp) s.lo (by norm_num : (0:ℝ) ≤ 0.005)).trans
  exact rpow_le_rpow_of_exponent_le s.last.vp (by norm_num)

theorem orderedInput [NeZero F] (h : Marked.Height k (log x)) (xp : 0 < x)
    (hF : (F:ℝ) ≤ exp ((log x)^(0.1:ℝ))) (ha : IsUnit a)
    (e : OrderBox.Frame x M U L N) : Input x a N (OrderBox.coeff L N a) := by
  refine ⟨ha,?_,?_,?_,OrderBox.mask L N a,?_,?_⟩
  · intro n
    unfold OrderBox.coeff
    split <;> simp
  · intro n hn
    obtain ⟨l,u⟩ := mem_Icc.mp (OrderBox.support a 1 n hn).1
    exact ⟨e.spread.trans (Nat.cast_le.mpr l),u⟩
  · exact fun n hn => (OrderBox.support a 1 n hn).2.2.1
  · exact fun p _ _ => OrderBox.moment (xt h xp).le L N a 1 p
  intro q _ hq hc χ hχ A d hA hd
  exact e.norm_fixed_prefix h hq hF hc χ hχ ha hA hd

def directWeight (x : ℝ) (j : ℕ) (b : Box x j) (L U : ℕ) (a : ZMod F) (D : ℕ) :=
  WindowII.fixedCoeff x j b a D L U

theorem directInput [NeZero F] (h : Marked.Height k (log x)) (xp : 0 < x)
    (hF : (F:ℝ) ≤ exp ((log x)^(0.1:ℝ))) (ha : IsUnit a)
    (hj : 1 ≤ j) (hj4 : j ≤ 4) (hb : b ∈ active x (Thin.Y x) j)
    (hII : TypeII x j b) (L U : ℕ) :
    Input x a (256*WindowI.N x j b) (directWeight x j b L U a) := by
  have hx := xt h xp
  refine ⟨ha,?_,?_,?_,?_,?_,?_⟩
  · intro n
    unfold directWeight WindowII.fixedCoeff
    split <;> simp
  · exact fun _ hn => directSpread h (WindowII.fixed_support hj hj4 hn)
  · intro n hn
    by_contra bad
    exact hn (by simp [directWeight,WindowII.fixedCoeff,bad])
  · intro D n
    simpa only [directWeight,one_mul] using
      WindowII.fixed_extra (x:=x) (j:=j) (b:=b) a 1 D L U n
  · intro p hp _
    have m := WindowII.fixed_moment hx.le hj hj4 hb a 1 L U (Icc 1 (256*WindowI.N x j b)) hp
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact m
  intro q _ hq hc χ hχ A d hA hd
  apply (WindowII.norm_fixed_prefix hx (OrderBox.large h) hj hj4 hb hII
    (WindowII.joint_size hq hF) hc χ hχ ha hA hd L U (256*WindowI.N x j b)).trans
  have leN : (WindowI.N x j b:ℝ) ≤ ((256*WindowI.N x j b:ℕ):ℝ) :=
    Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (by decide))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right leN (by positivity)) (exp_pos _).le) (by positivity)

/-- The fixed class tests on the short and long factors imply the original
class test on their product, independently of the moving kernel. -/
theorem Input.product {α : ℕ → ℝ} {β : ℕ → ℕ → ℂ} {c : ZMod F} {m n : ℕ}
    (h : Input x a N β) (hm : gate (c*a⁻¹) α m ≠ 0) (hn : β 1 n ≠ 0) :
    ((m*n:ℕ):ZMod F) = c := by
  have e : (m:ZMod F) = c*a⁻¹ := by
    by_contra ne
    exact hm (ite_eq_right ne)
  rw [Nat.cast_mul,e,h.fixed n hn,mul_assoc,ZMod.inv_mul_of_unit _ h.unit,mul_one]

#print axioms fixedSize
#print axioms orderedInput
#print axioms directInput
#print axioms Input.product
end Gap287.G41.HB.Windows
end
