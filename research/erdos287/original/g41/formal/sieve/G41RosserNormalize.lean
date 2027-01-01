import G41RosserSlope
import G41RosserMesh

/-! Exact normalization. The two mesh comparisons force exp(H_n)/(n+1)
and exp(H_n)/n to bracket the scale. Both converge to exp γ. -/
noncomputable section
namespace Gap287.G41.Rosser
open Real Price Filter
open scoped Topology
set_option maxHeartbeats 2500000

variable {C : Curves} {c x : ℝ} {n : ℕ}

theorem GlobalLaw.lowerMesh (e : GlobalLaw C) (np : 0 < n) (m : ℕ) :
    discrete n m ≤ mesh C n m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => rw [discrete,e.meshStart np (Nat.zero_le _)]
    | succ m =>
      rw [discrete]
      split
      next h =>
        apply add_le_of_le_sub_left
        rw [div_le_iff₀ (by positivity),mul_comm]
        have lo := (e.meshStep np h).1
        exact (ih (m-n) (by omega)).trans (lo.trans
          (mul_le_mul_of_nonneg_left (sub_le_sub_left (ih m (by omega)) _) (by positivity)))
      next h =>
        rw [add_zero]
        exact (ih m (by omega)).trans_eq (by
          rw [e.meshStart np (show m ≤ n by omega),e.meshStart np (show m+1 ≤ n by omega)])

theorem GlobalLaw.upperMesh (e : GlobalLaw C) (n m : ℕ) :
    mesh C (n+1) (m+1) ≤ discrete n m := by
  have np : 0 < n+1 := by omega
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => rw [discrete,e.meshStart np (by omega)]
    | succ m =>
      rw [discrete]
      split
      next h =>
        have hi := (e.meshStep np (show n+1 ≤ m+1 by omega)).2
        rw [Nat.cast_succ,show m+1+1-(n+1) = m-n+1 by omega] at hi
        apply sub_le_iff_le_add'.mp
        rw [le_div_iff₀ (by positivity),mul_comm]
        exact (mul_le_mul_of_nonneg_left (sub_le_sub_left (ih m (by omega)) _) (by positivity)).trans
          (hi.trans (ih (m-n) (by omega)))
      next h =>
        rw [add_zero,e.meshStart np (show m+1+1 ≤ n+1 by omega)]
        have a := ih m (by omega)
        rwa [e.meshStart np (show m+1 ≤ n+1 by omega)] at a

theorem Normalized.bothBounds (e : Normalized C c) (h : 1 ≤ x) :
    x-c ≤ c*both C x ∧ c*both C x ≤ x+c := by
  have p := zero_le_one.trans h
  have t := mul_le_mul_of_nonneg_left (e.leTwo h) e.cp.le
  obtain ⟨l,u⟩ := e.balance e.cp e.limit h
  unfold G spread at t
  unfold both mean
  constructor <;> linarith only [t,mul_le_mul_of_nonneg_left l p,mul_le_mul_of_nonneg_left u p]

theorem Normalized.meshBounds (e : Normalized C c) (np : 0 < n) (m : ℕ) :
    (m:ℝ)+n-n*c ≤ (n:ℝ)*c*mesh C n m ∧
    (n:ℝ)*c*mesh C n m ≤ (m:ℝ)+n+n*c := by
  have p : 0 < (n:ℝ) := by exact_mod_cast np
  have h := e.bothBounds (show 1 ≤ (m:ℝ)/n+1 from le_add_of_nonneg_left (by positivity))
  have a := mul_le_mul_of_nonneg_left h.1 p.le
  have b := mul_le_mul_of_nonneg_left h.2 p.le
  rw [mul_sub,mul_add,mul_div_cancel₀ _ p.ne',mul_one] at a
  rw [mul_add,mul_add,mul_div_cancel₀ _ p.ne',mul_one] at b
  rw [mul_assoc]
  exact ⟨a,b⟩

theorem Normalized.top (e : Normalized C c) (np : 0 < n) :
    c ≤ exp (harmonic n) / n := by
  have p : 0 < (n:ℝ) := by exact_mod_cast np
  have h (m : ℕ) : ((n:ℝ)*c-exp (harmonic n))*m ≤
      exp (harmonic n)*(n+n*c) - n*c := by
    have u := (lowerSlope n m).trans (mul_le_mul_of_nonneg_left
      (e.lowerMesh np m) (exp_pos _).le)
    have b := mul_le_mul_of_nonneg_left u (mul_pos p e.cp).le
    have q := mul_le_mul_of_nonneg_left (e.meshBounds np m).2 (exp_pos (harmonic n : ℝ)).le
    linarith only [b,q]
  rw [le_div_iff₀ p,mul_comm]
  exact sub_nonpos.mp (boundedGrowth h)

theorem Normalized.bottom (e : Normalized C c) (n : ℕ) :
    exp (harmonic n) / ((n:ℝ)+1) ≤ c := by
  let N := (n:ℝ)+1
  have np : 0 < N := by unfold N;positivity
  have p := mul_pos np e.cp
  have t : slope n ((N*c)⁻¹) := by
    refine ⟨0,1,fun m => ?_⟩
    have l := (e.meshBounds (Nat.succ_pos n) (m+1)).1
    rw [Nat.cast_succ,Nat.cast_succ] at l
    have q := mul_le_mul_of_nonneg_left (e.upperMesh n m) p.le
    rw [Nat.add_zero,inv_mul_eq_div,div_le_iff₀ p]
    unfold N at q ⊢
    linarith only [l,q,Nat.cast_nonneg (α := ℝ) n]
  have h := upperSlope t
  rw [inv_mul_eq_div,div_le_one p] at h
  rw [div_le_iff₀ np,mul_comm c]
  exact h

theorem Normalized.exactScale (e : Normalized C c) : c = exp eulerMascheroniConstant := by
  apply le_antisymm
  · apply ge_of_tendsto tendsto_eulerMascheroniSeq'.rexp
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n h
    change c ≤ exp (eulerMascheroniSeq' n)
    rw [eulerMascheroniSeq',if_neg h.ne',exp_sub,exp_log (by positivity)]
    exact e.top h
  apply le_of_tendsto tendsto_eulerMascheroniSeq.rexp
  apply Eventually.of_forall
  intro n
  change exp (eulerMascheroniSeq n) ≤ c
  rw [eulerMascheroniSeq,exp_sub,exp_log (by positivity)]
  exact e.bottom n

theorem GlobalLaw.normalized (e : GlobalLaw C) :
    Normalized C (exp eulerMascheroniConstant) := by
  obtain ⟨s,h⟩ := e.normalize
  exact h.exactScale ▸ h

theorem normalized : Normalized full (exp eulerMascheroniConstant) := fullLaw.normalized

#print axioms GlobalLaw.lowerMesh
#print axioms GlobalLaw.upperMesh
#print axioms Normalized.bothBounds
#print axioms Normalized.meshBounds
#print axioms Normalized.top
#print axioms Normalized.bottom
#print axioms Normalized.exactScale
#print axioms GlobalLaw.normalized
#print axioms normalized
end Gap287.G41.Rosser
