import G41RosserStep

/-! Uniform error by induction on the number of available primes. -/
noncomputable section
namespace Gap287.G41.Rosser
open Real Price Finset
set_option maxHeartbeats 2200000

variable {P : Finset ℕ} {g : ℕ → ℝ} {up : Bool} {a : Bool → ℝ → ℝ} {D s z : ℝ}

theorem nilErr (g : ℕ → ℝ) (up : Bool) (D : ℝ) :
    deviation ∅ up D g = 0 := by
  have empty (u : Bool) : weight ∅ u D g = 1 := by rw [descend];simp [front]
  simp [deviation,empty,survival]

theorem inductionBound (f : Profile a) (h0 : Density P g z) (zp : 0 < z)
    (level : D = s*z) (dom : cutoff up ≤ s)
    (N : ℕ) (card : (through P z).card ≤ N) :
    err P g up D z ≤ miss P g z * major a up s := by
  induction N generalizing z D s up with
  | zero =>
    rw [err,card_eq_zero.mp (by omega : (through P z).card = 0),nilErr]
    exact mul_nonneg (h0.pos z).le (f.range dom).1
  | succ n ih =>
    obtain ⟨T,lo,sum⟩ := L6 h0 zp level dom (f.cont _) (f.monotone dom)
      (fun _ h => (f.range ((watch dom).trans h)).1)
    apply le_trans _ (L7 f h0 zp level dom lo)
    rw [L5 h0.pr zp level dom]
    apply add_le_add le_rfl
    apply le_trans _ sum
    apply sum_le_sum
    intro p hp
    obtain ⟨pos,_,atLevel,step⟩ := child h0.pr dom hp
    have below := (mem_filter.mp hp).2.trans_le (newBounds zp level dom).2.2
    have fewer := l5Count h0.pr zp level dom hp
    have prev := ih (h0.narrow below.le) pos step atLevel
      (Nat.le_of_lt_succ (fewer.trans_le card))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left prev (h0.range _ (mem_filter.mp hp).1).1

theorem L2 (f : Profile a) (h0 : Density P g z) (zp : 0 < z)
    (level : D = s*z) (dom : cutoff up ≤ s) :
    err P g up D z / miss P g z ≤ a up s + E := by
  have bound := inductionBound f h0 zp level dom _ le_rfl
  apply (div_le_iff₀ (h0.pos z)).mpr
  rw [mul_comm (_ + E)]
  exact bound.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_of_le_one_right (by norm_num [E]) (hOne (radiusFacts dom).1)))
    (h0.pos _).le)

#print axioms nilErr
#print axioms inductionBound
#print axioms L2
end Gap287.G41.Rosser
