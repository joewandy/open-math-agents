import G41FirstAbel
import G41FirstEndpoint

/-! The first prime of each labelled word, with the bin closed at its
left edge and open at its right edge. The separate cut at u is closed. -/
noncomputable section
namespace Gap287.G41.Short
open Finset Real Marked
open scoped Classical
set_option maxHeartbeats 2300000

private lemma leadIoc {V u : ℝ} (vp : 0 < V) (up : 0 < u) (a : ℕ) :
    lead V a u = (Ioc (⌈exp (V*((a:ℝ)/68))⌉₊-1)
      (min (⌈exp (V*((a+1:ℝ)/68))⌉₊-1) ⌊u⌋₊)).filter Nat.Prime := by
  ext p
  have lo : ⌈exp (V*((a:ℝ)/68))⌉₊-1 < p ↔ exp (V*((a:ℝ)/68)) ≤ p := by
    have hp := Nat.ceil_pos.mpr (exp_pos (V*((a:ℝ)/68)))
    rw [← Nat.ceil_le]
    omega
  have hi : p ≤ ⌈exp (V*((a+1:ℝ)/68))⌉₊-1 ↔ (p:ℝ) < exp (V*((a+1:ℝ)/68)) := by
    have hp := Nat.ceil_pos.mpr (exp_pos (V*((a+1:ℝ)/68)))
    rw [← Nat.lt_ceil]
    omega
  rw [lead,mem_filter,Substitution.memBin vp,Reverse.physicalInterval vp,Set.mem_Ico,
    mem_filter,mem_Ioc,le_min_iff,lo,hi,Nat.le_floor_iff up.le]
  tauto

private lemma firstLower {V : ℝ} (v : 10^10 < V) {a : ℕ} (ha : 4 ≤ a) :
    exp (0.056 * V) ≤ ((⌈exp (V*((a:ℝ)/68))⌉₊-1:ℕ):ℝ) := by
  have vp : 0 < V := by linarith only [v]
  have la : (4:ℝ) ≤ a := by exact_mod_cast ha
  have room : 0.056 * V + 1 ≤ V*((a:ℝ)/68) := by nlinarith only [la,vp,v]
  have hp := Nat.ceil_pos.mpr (exp_pos (V*((a:ℝ)/68)))
  rw [Nat.cast_sub hp,Nat.cast_one,le_sub_iff_add_le]
  apply le_trans _ (Nat.le_ceil _)
  calc
    _ ≤ exp (0.056 * V) * exp 1 := by
      have low := one_le_exp_iff.mpr (show 0 ≤ 0.056 * V by positivity)
      nlinarith only [low,add_one_le_exp 1]
    _ ≤ _ := by rw [← exp_add];exact exp_le_exp.mpr room

variable (b : Forms) {M : ℕ} (big : Family.threshold (Family.exponent 4083 4079) ≤ M)
include big

private lemma firstInterval (bv : BV.Input) {m n : ℕ} {u : ℝ}
    (lo : exp (0.056 * Length.V b M) ≤ (m:ℝ)) (lt : m < n) (nu : (n:ℝ) ≤ u) :
    ∃ E : ℕ → ℝ, (∀ q ∈ small (Length.V b M), 0 ≤ E q ∧ ∀ r : ℕ, r.Coprime q →
      |firstCount ((Ioc m n).filter Nat.Prime) q r -
        (((Ioc m n).filter Nat.Prime).card:ℝ)/(q.totient:ℝ)| ≤ E q) ∧
      ∑ q ∈ small (Length.V b M), loss b.k q * E q ≤ pay (Length.V b M) * u := by
  have vp := Length.logPower b big
  have mp := (exp_pos _).trans_le lo
  have cut := (le_log_iff_exp_le mp).mpr lo
  have ml := (firstHeight b big cut).vp
  have low (i) (hi : i ∈ Icc m n) : (m:ℝ) ≤ i := by exact_mod_cast (mem_Icc.mp hi).1
  have high (i) (hi : i ∈ Icc m n) : (i:ℝ) ≤ u :=
    (Nat.cast_le.mpr (mem_Icc.mp hi).2).trans nu
  choose! E ctl cost using fun i (hi : i ∈ Icc m n) =>
    firstEndpoint b big bv (mp.trans_le (low i hi)) (high i hi)
      (cut.trans (log_le_log mp (low i hi)))
  refine ⟨firstBill m n E,?_,?_⟩
  · intro q hq
    obtain ⟨qp,qu⟩ := mem_Icc.mp hq
    have qm : (q:ℝ) ≤ m := ((Nat.le_floor_iff (exp_pos _).le).mp qu).trans
      ((exp_le_exp.mpr (by linarith only [vp])).trans lo)
    have cop (p) (hp : p ∈ (Ioc m n).filter Nat.Prime) : p.Coprime q := by
      obtain ⟨h,pr⟩ := mem_filter.mp hp
      have e := (Nat.cast_le.mp qm).trans_lt (mem_Ioc.mp h).1
      exact pr.coprime_iff_not_dvd.mpr (fun d => e.not_ge (Nat.le_of_dvd qp d))
    have pair (r s : ℕ) (rc : r.Coprime q) (sc : s.Coprime q) :=
      firstPair (E := E) mp ml lt rc sc (fun i hi => (ctl i hi q hq).2)
    refine ⟨(abs_nonneg _).trans (pair 1 1 (Nat.coprime_one_left _) (Nat.coprime_one_left _)),?_⟩
    exact fun r rc => firstMean qp cop fun s sc => pair r s rc sc
  have up := mp.trans_le (high m (mem_Icc.mpr ⟨le_rfl,lt.le⟩))
  have pos : 0 ≤ pay (Length.V b M) * u / 4 := by unfold pay;positivity
  exact (firstPrice mp ml lt pos cost).trans (by linarith only)

theorem first (bv : BV.Input) : First b.k (Length.V b M) := by
  intro a ha _ u up
  have vp := Length.logPower b big
  rw [leadIoc vp up]
  let m := ⌈exp (Length.V b M*((a:ℝ)/68))⌉₊-1
  let n := min (⌈exp (Length.V b M*((a+1:ℝ)/68))⌉₊-1) ⌊u⌋₊
  by_cases lt : m < n
  · exact firstInterval b big bv (firstLower (Rounding.large b big) ha) lt
      ((Nat.le_floor_iff up.le).mp (min_le_right _ _))
  have empty : Ioc m n = ∅ := Ioc_eq_empty_of_le (le_of_not_gt lt)
  refine ⟨fun _ => 0,?_,?_⟩
  · rw [empty]
    simp
  simp only [mul_zero,sum_const_zero]
  unfold pay
  positivity

#print axioms first
end Gap287.G41.Short
