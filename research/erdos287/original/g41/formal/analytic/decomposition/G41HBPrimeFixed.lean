import G41HBOrdered
import G41HBPrimeRate
import G41HBFixed

/-! The reversed head prime in one fixed unit class. Its interval endpoints
and the extra coprimality mask are retained exactly, including both endpoints. -/
noncomputable section
namespace Gap287.G41.HB.OrderBox
open Finset Real
open scoped Classical
set_option maxHeartbeats 2400000

variable {F q k M U L N D d : ℕ} {x : ℝ}

def coeff (L N : ℕ) (a : ZMod F) (D n : ℕ) : ℂ :=
  if n ∈ Icc L N ∧ n.Prime ∧ (n:ZMod F) = a ∧ n.Coprime D then 1 else 0

theorem mask (L N : ℕ) (a : ZMod F) (A n : ℕ) :
    (if n.Coprime A then coeff L N a 1 n else 0) = coeff L N a A n := by
  have one : n.Coprime 1 := Nat.coprime_one_right n
  unfold coeff
  split_ifs <;> first | rfl | exfalso; tauto

theorem support (a : ZMod F) (D n : ℕ) (h : coeff L N a D n ≠ 0) :
    n ∈ Icc L N ∧ n.Prime ∧ (n:ZMod F) = a ∧ n.Coprime D := by
  by_contra e
  exact h (ite_eq_right e)

theorem bound (L N : ℕ) (a : ZMod F) (D n : ℕ) : ‖coeff L N a D n‖ ≤ 1 := by
  unfold coeff
  split <;> simp

theorem moment (hx : 1 ≤ x) (L N : ℕ) (a : ZMod F) (D p : ℕ) :
    (∑ n ∈ Icc 1 N, ‖coeff L N a D n‖^p) ≤
      (2+log x)^(8*p) * ((N:ℝ) * (1+log (256*x))^(2^(8*p):ℕ)) := by
  have x1 := log_nonneg hx
  have x2 := log_nonneg (show 1 ≤ 256*x by linarith)
  calc
    _ ≤ ∑ _n ∈ Icc 1 N, (1:ℝ)^p :=
      sum_le_sum fun n _ => pow_le_pow_left₀ (norm_nonneg _) (bound L N a D n) p
    _ = (N:ℝ) := by simp [Nat.card_Icc]
    _ ≤ _ := by
      have t : 1 ≤ (2 + log x)^(8*p) := one_le_pow₀ (by linarith)
      have s : 1 ≤ (1 + log (256*x))^(2^(8*p):ℕ) := one_le_pow₀ (by linarith)
      exact (le_mul_of_one_le_right (Nat.cast_nonneg N) s).trans
        (le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans s)) t)

theorem Frame.fixed [NeZero q] [NeZero F] (e : Frame x M U L N) (h : Marked.Height k (log x))
    (hq : (q:ℝ) ≤ exp ((log x)^(0.1:ℝ))) (hF : (F:ℝ) ≤ exp ((log x)^(0.1:ℝ)))
    (hc : q.Coprime F) (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {a : ZMod F} (ha : IsUnit a) (hd : 1 ≤ d) :
    ‖∑ n ∈ (Ioc (L-1) N).filter Nat.Prime with ((n:ℕ):ZMod F) = a,
      (if n.Coprime d then (1:ℂ) else 0) * χ n‖ ≤
      (N:ℝ) * (d.divisors.card:ℝ)^2 * exp (-((log x)^(0.15:ℝ))) := by
  refine WindowII.class_bound ha ((Ioc (L-1) N).filter Nat.Prime) _ fun ψ => ?_
  have hqF : ((q*F:ℕ):ℝ) ≤ exp (2*(log x)^(0.1:ℝ)) := by
    rw [Nat.cast_mul]
    exact WindowII.joint_size hq hF
  have s := PrimeCore.signed (large h) (e.lower h)
    (show log N ≤ log x by linarith only [e.hi,h.vp]) hqF
    (WindowII.joint χ ψ) (WindowII.joint_nonprincipal hc χ hχ ψ) hd
  simp_rw [WindowII.joint_apply,← mul_assoc] at s
  exact s

/-- This is the signed prefix required by the small-conductor column estimate.
Both masks can have arbitrary positive moduli. -/
theorem Frame.norm_fixed_prefix [NeZero q] [NeZero F]
    (e : Frame x M U L N) (h : Marked.Height k (log x))
    (hq : (q:ℝ) ≤ exp ((log x)^(0.1:ℝ))) (hF : (F:ℝ) ≤ exp ((log x)^(0.1:ℝ)))
    (hc : q.Coprime F) (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {a : ZMod F} (ha : IsUnit a) (hD : 1 ≤ D) (hd : 1 ≤ d) :
    ‖∑ n ∈ Icc 1 N, (if n.Coprime d then coeff L N a D n else 0) * χ n‖ ≤
      ((N:ℝ) * (D.divisors.card:ℝ)^2 * exp (-((log x)^(0.15:ℝ)))) *
        (d.divisors.card:ℝ)^2 := by
  have r := e.fixed h hq hF hc χ hχ ha (d := D*d) (Nat.mul_pos hD hd)
  have eq : (Ioc (L-1) N).filter Nat.Prime =
      (Icc 1 N).filter (fun n => n ∈ Icc L N ∧ n.Prime) := by
    ext n
    have lt := e.lp.pos
    by_cases hn : n.Prime
    · simp only [mem_filter,mem_Icc,mem_Ioc,hn,and_true]
      omega
    simp [hn]
  rw [eq,filter_filter,sum_filter] at r
  refine le_trans ?_ (r.trans ?_)
  · apply le_of_eq
    congr 1
    refine sum_congr rfl fun n _ => ?_
    simp only [coeff,Nat.coprime_mul_iff_right,ite_mul,zero_mul]
    split_ifs <;> first | rfl | exfalso; tauto
  have cp : ((D*d).divisors.card:ℝ) ≤ (D.divisors.card:ℝ)*d.divisors.card := by
    exact_mod_cast Erdos287.ProgressionDivisors.card_divisors_mul_le D d
  calc
    _ ≤ (N:ℝ) * ((D.divisors.card:ℝ)*d.divisors.card)^2 *
        exp (-((log x)^(0.15:ℝ))) := by gcongr
    _ = _ := by ring

#print axioms mask
#print axioms support
#print axioms bound
#print axioms moment
#print axioms Frame.fixed
#print axioms Frame.norm_fixed_prefix
end Gap287.G41.HB.OrderBox
end
