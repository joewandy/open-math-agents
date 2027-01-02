import G41EndpointInput
import G41MarkHeight
import Mathlib.Data.ZMod.Basic

/-! The explicit mean discrepancy used here is stated at the complete
modulus. The bound is public. The local reduction proves the floor,
unit-class and von Mangoldt normalization required at each endpoint. -/
noncomputable section
namespace Gap287.G41.BV
open Finset Real
open scoped Classical
set_option maxHeartbeats 2200000

def psi (n q : ℕ) (a : ZMod q) : ℝ :=
  ∑ m ∈ Icc 1 n, if a = (m : ZMod q) then ArithmeticFunction.vonMangoldt m else 0

def sup (x : ℝ) (q : ℕ) :=
  ⨆ a : (ZMod q)ˣ, |psi ⌊x⌋₊ q (a : ZMod q) - x/(q.totient:ℝ)|

def Input : Prop := ∀ {x d : ℝ}, exp 256 ≤ x → 0 < d → d ≤ 1/1000 →
  ∀ Q : ℕ, (Q:ℝ) ≤ x^(1/2-d) →
    (∑ q ∈ Icc 1 Q, sup x q) ≤ 10000000000000 * (1+log x)^8 * x^(1-d)

theorem unit {a q : ℕ} (x : ℝ) (hq : 0 < q) (ha : a.Coprime q) :
    |Marked.prior ArithmeticFunction.vonMangoldt q a x - x/(q.totient:ℝ)| ≤ sup x q := by
  let : NeZero q := ⟨hq.ne'⟩
  have e : Marked.prior ArithmeticFunction.vonMangoldt q a x =
      psi ⌊x⌋₊ q (ZMod.unitOfCoprime a ha) := by
    rw [Marked.prior,Marked.classSet,sum_filter,psi,ZMod.coe_unitOfCoprime]
    refine sum_congr rfl ?_
    intro n _
    simp only [eq_comm (a := (a : ZMod q)),ZMod.natCast_eq_natCast_iff]
  rw [e]
  exact le_ciSup (Set.finite_range (fun u : (ZMod q)ˣ =>
    |psi ⌊x⌋₊ q (u : ZMod q) - x/(q.totient:ℝ)|)).bddAbove (ZMod.unitOfCoprime a ha)

theorem application (h : Input) {x : ℝ} (hx : exp 256 ≤ x) : Endpoint.Input x := by
  have xp := (exp_pos _).trans_le hx
  have e : Marked.moduli 1 x = Icc 1 ⌊exp (0.4995*log x)⌋₊ := by simp [Marked.moduli]
  refine ⟨sup x,?_,?_⟩
  · intro q hq
    rw [e] at hq
    have p : 0 < q := (mem_Icc.mp hq).1
    exact ⟨(abs_nonneg _).trans (unit x p (Nat.coprime_one_left q)),fun a ha => unit x p ha⟩
  rw [e]
  apply h (d := 0.0005) hx (by norm_num) (by norm_num)
  rw [rpow_def_of_pos xp,show log x * (1/2 - 0.0005) = 0.4995*log x by ring]
  exact Nat.floor_le (exp_pos _).le

theorem fromHeight (h : Input) {k : ℕ} {x : ℝ} (p : 0 < x)
    (ht : Marked.Height k (log x)) : Endpoint.Input x := by
  apply application h
  rw [← le_log_iff_exp_le p]
  have v := log_le_self ((zero_le_one.trans ht.vp) : 0 ≤ log x)
  nlinarith only [v,ht.guard,ht.kp]

#print axioms unit
#print axioms application
#print axioms fromHeight
end Gap287.G41.BV
