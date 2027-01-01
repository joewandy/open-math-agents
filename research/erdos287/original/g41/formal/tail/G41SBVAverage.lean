import G41SBVArrays
import G41Near
import G41First

/-! Weighted progression discrepancies for each switched profile, for
every complete modulus through the common endpoint in G41Near. -/
noncomputable section
namespace Gap287.G41.SBV
open Finset Real
open scoped Classical
set_option maxHeartbeats 3100000

variable {k R Q : ℕ} {V x : ℝ} {y : List ℕ}

private theorem budget (h : Marked.Height k V) (xp : 0 < x)
    (rr : (R:ℝ)^2*Short.pay V ≤ 100) (rl : (R:ℝ) ≤ exp (0.027*V))
    (seed : Short.switched k V y x) :
    ∃ E : ℕ → ℝ, (∀ d ∈ Icc 1 R, 0 ≤ E d ∧ ∀ t : ℕ, t.Coprime d →
      |residue ⌊x⌋₊ (Term.count V y) d t - mass ⌊x⌋₊ (Term.count V y)/(d.totient:ℝ)| ≤ E d) ∧
      (R:ℝ)^2 * (∑ d ∈ Icc 1 R, E d) ≤ 100*(2+2*V)^17*x := by
  obtain ⟨E,ctrl,cap⟩ := seed
  have vp := zero_lt_one.trans_le h.vp
  have sub : Icc 1 R ⊆ Short.small V := Icc_subset_Icc le_rfl (Nat.le_floor rl)
  have massEq : Term.mass V y x = mass ⌊x⌋₊ (Term.count V y) := by
    have eq : Ioc 0 ⌊x⌋₊ = Icc 1 ⌊x⌋₊ := by ext; simp only [mem_Ioc,mem_Icc];omega
    rw [Term.mass,eq]; rfl
  refine ⟨E,?_,?_⟩
  · intro d hd
    have z := ctrl d (sub hd)
    rw [massEq] at z
    exact z
  have w : ∑ d ∈ Icc 1 R, E d ≤ Short.pay V*x*(2+V)^17 := by
    have lower (d) (hd : d ∈ Icc 1 R) : 1 ≤ Marked.loss k d := by
      apply one_le_pow₀
      have dp := (mem_Icc.mp hd).1
      exact_mod_cast card_pos.mpr (show d.divisors.Nonempty from
        ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,Nat.ne_of_gt dp⟩⟩)
    apply (sum_le_sum fun d hd => le_mul_of_one_le_left (ctrl d (sub hd)).1 (lower d hd)).trans
    exact (sum_le_sum_of_subset_of_nonneg sub fun q hq _ =>
      mul_nonneg (show 0 ≤ Marked.loss k q by unfold Marked.loss;positivity) (ctrl q hq).1).trans cap
  apply (mul_le_mul_of_nonneg_left w (sq_nonneg (R:ℝ))).trans
  calc
    _ = ((R:ℝ)^2*Short.pay V)*(2+V)^17*x := by ring
    _ ≤ 100*(2+2*V)^17*x := by
       have ep : 0 ≤ Short.pay V := by unfold Short.pay;positivity
       gcongr
       linarith only [vp]

/-- The same complete-modulus range as the direct prime estimate, with
the actual unrestricted count as the numerator of every main term. -/
theorem average (h : Marked.Height k V) (xp : 0 < x)
    (lo : V ≤ log x) (hi : log x ≤ 2*V) (first : Short.First k V)
    (hy : y ∈ Switched.negativeSet) :
    Short.Average k (Large.near x) (Term.count V y) x (Term.mass V y x)
      (Error.loss x) := by
  let Q := Large.edge x
  let R := reserve V
  have vp := zero_lt_one.trans_le h.vp
  obtain ⟨rp,rq,qx,qr,rc,rl,rr⟩ := Large.edgeData h xp lo hi
  have Xl : 2 ≤ ⌊x⌋₊ := Nat.le_floor
    (le_trans (by exact_mod_cast (rp.trans rq)) qx)
  have seed := Short.product h.vp first hy xp
  obtain ⟨E,ctrl,cap⟩ := budget h xp rr rl seed
  obtain ⟨F,ctl,bill⟩ := raw Xl (Nat.floor_le xp.le) rp rq qx qr
    (show 1 ≤ 2+2*V by linarith only [vp]) (by linarith only [hi])
    (arrays vp rc _ hy) ctrl cap
  have massEq : Term.mass V y x = mass ⌊x⌋₊ (Term.count V y) := by
    have e : Ioc 0 ⌊x⌋₊ = Icc 1 ⌊x⌋₊ := by ext; simp only [mem_Ioc,mem_Icc];omega
    rw [Term.mass,e]; rfl
  rw [massEq]
  exact ⟨F,fun d hd => ⟨(ctl d hd).1.1,(ctl d hd).2⟩,
    uniformCost h xp lo hi qx F (fun d hd => ⟨(ctl d hd).1.1,
      (ctl d hd).1.2.trans (div_le_div_of_nonneg_right
        (by linarith only [mul_nonneg vp.le xp.le, xp]) (by positivity))⟩) bill⟩

#print axioms average
end Gap287.G41.SBV
