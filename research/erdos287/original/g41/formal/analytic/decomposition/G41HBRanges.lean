import G41HBAtoms
import G41HBPacked
import G41DoubleSlots
import G41DoubleRanks

/-! A moving-modulus layout from dyadic lengths and two explicit fibre
multiplicities. The shared modulus counts its auxiliary part exactly once.
No default label is needed for a row with no active columns. -/
noncomputable section
namespace Gap287.G41.HB.Dilated
open Finset Real Gap287.G41.Double
open scoped Classical
set_option maxHeartbeats 3000000

variable {I J A B Y Z : Type} {i k d F : ℕ} {S R v L : ℝ} {b : Forms}
    {α : ℤ} {f : Double.Family I J} {p : Plans f α A Y B Z}

structure Ranges (p : Plans f α A Y B Z) (F : ℕ) (S R v : ℝ) (d : ℕ) : Prop where
  shared : ∀ a ∈ f.outside, S ≤ ((p.s a*p.q a:ℕ):ℝ) ∧ ((p.s a*p.q a:ℕ):ℝ) ≤ 2*S
  inner : ∀ a ∈ f.outside, ∀ j ∈ f.inside a, R ≤ (f.atom a j).r ∧ ((f.atom a j).r:ℝ) ≤ 2*R
  unit : ∀ a ∈ f.outside, ∀ j ∈ f.inside a, (f.atom a j).q.Coprime F
  weight : ∀ a ∈ f.outside, ∀ j ∈ f.inside a, ‖f.weight a j‖ ≤ 1
  outerMult : Multiplicity f.outside (fun a => p.s a*p.q a) d
  innerMult : ∀ a ∈ f.outside, Multiplicity (f.inside a) (fun j => (f.atom a j).r) d
  small : (d:ℝ) ≤ Shifts.allowance v

def baseClass (f : Double.Family I J) (a : I) :=
  if h : (f.inside a).Nonempty then (f.atom a h.choose).c else 1

theorem base_unit (p : Plans f α A Y B Z) (a : I) (ha : a ∈ f.outside) :
    (baseClass f a).Coprime (p.s a*p.q a) := by
  unfold baseClass
  split
  next h =>
    rw [← p.shared _ ha _ h.choose_spec]
    exact (Nat.coprime_mul_iff_right.mp (f.atom a h.choose).unit).1
  exact Nat.coprime_one_left _

theorem base_valid (p : Plans f α A Y B Z) (a : I) (ha : a ∈ f.outside)
    (j : J) (hj : j ∈ f.inside a) :
    (f.atom a j).s = p.s a*p.q a ∧ (f.atom a j).c ≡ baseClass f a [MOD p.s a*p.q a] := by
  have e : (f.inside a).Nonempty := ⟨j,hj⟩
  rw [baseClass,dite_eq_left e]
  exact ⟨p.shared _ ha _ hj,p.agree _ ha _ hj _ e.choose_spec⟩

theorem fibre {T : Finset I} {r : I → ℕ} (m : Multiplicity T r d)
    (n : ℕ) : (∑ a ∈ T, mark (r a = n)) ≤ (d:ℝ) := by
  rw [marks T (fun a => r a = n)]
  exact Nat.cast_le.mpr (m n)

theorem twice (h : Marked.Height k v) : 2 ≤ Rates.weights v := by
  rw [Rates.weights,← log_le_log_iff (by norm_num) (exp_pos _),log_exp]
  exact log_two_lt_d9.le.trans ((by norm_num : (0.6931471808:ℝ) ≤ 1).trans
    (one_le_rpow h.vp (by norm_num : (0:ℝ) ≤ 0.038)))

theorem fibreBudget (h : Marked.Height k v) (sm : (d:ℝ) ≤ Shifts.allowance v) :
    2*(d:ℝ) ≤ Rates.weights v := by
  have a : 2 ≤ Shifts.cost v := by
    rw [Shifts.cost,← log_le_log_iff (by norm_num) (exp_pos _),log_exp]
    exact log_two_lt_d9.le.trans ((by norm_num : (0.6931471808:ℝ) ≤ 1).trans
      (one_le_rpow h.vp (by norm_num : (0:ℝ) ≤ 0.035)))
  exact (mul_le_mul a sm (Nat.cast_nonneg _) ((by norm_num : (0:ℝ) ≤ 2).trans a)).trans
    (Shifts.fit h)

theorem Ranges.su (e : Ranges p F S R v d) (h : Marked.Height k v) (sp : 1 ≤ S)
    (a : I) (ha : a ∈ f.outside) : ((p.s a*p.q a:ℕ):ℝ) ≤ Rates.weights v*S :=
  (e.shared _ ha).2.trans (mul_le_mul_of_nonneg_right (twice h) (zero_le_one.trans sp))

theorem Ranges.mult (e : Ranges p F S R v d) (a : I) (ha : a ∈ f.outside) (r : ℕ) :
    (∑ j ∈ f.inside a, mark ((f.atom a j).r = r)) ≤ Shifts.allowance v :=
  (fibre (e.innerMult _ ha) r).trans e.small

theorem Ranges.card (e : Ranges p F S R v d) (h : Marked.Height k v) (sp : 1 ≤ S) :
    (f.outside.card:ℝ) ≤ S*Rates.weights v := by
  have ss := zero_lt_one.trans_le sp
  have pos (a) (ha : a ∈ f.outside) : 0 < p.s a*p.q a :=
    Nat.cast_pos.mp (ss.trans_le (e.shared _ ha).1)
  apply (e.outerMult.total (show 0 ≤ 2*S by positivity) pos (fun _ ha => (e.shared _ ha).2)).trans
  rw [mul_comm 2,mul_assoc]
  exact mul_le_mul_of_nonneg_left (fibreBudget h e.small) ss.le

theorem basicHeight (h : Marked.Height k v) : Rates.Height v :=
  ⟨h.vp,by nlinarith only [h.kp,h.guard]⟩

theorem fourGuard (h : Marked.Height k v) : 4 ≤ Rates.guard v := by
  rw [Rates.guard,← log_le_log_iff (by norm_num) (exp_pos _),log_exp]
  linarith only [Rates.large (basicHeight h),log_le_self (by norm_num : (0:ℝ) ≤ 4)]

def Ranges.layout (e : Ranges p F S R v d) (h : Marked.Height b.k v)
    (sel : Shifts.Selected b i v f) (sp : 1 ≤ S) (rp : 1 ≤ R)
    (mp : 1 ≤ L) (qm : S*R*Rates.guard v ≤ L) (rl : log R ≤ v) :
    Rates.layout (Rates.window mp) f v S R F ⌊2*R⌋₊ := by
  have t := basicHeight h
  have r := zero_lt_one.trans_le rp
  have s := zero_lt_one.trans_le sp
  have up : 1 ≤ ⌊2*R⌋₊ := Nat.le_floor (by push_cast; linarith only [rp])
  have ub : (⌊2*R⌋₊:ℝ) ≤ 2*R := Nat.floor_le (by positivity)
  have lg : log (⌊2*R⌋₊:ℝ) ≤ 2*v := by
    apply (log_le_log (Nat.cast_pos.mpr up) ub).trans
    rw [log_mul (by norm_num) r.ne']
    linarith only [rl,h.vp,log_two_lt_d9]
  exact {
    shared := fun a => p.s a*p.q a
    base := baseClass f
    pp := Rates.weightOne t
    sp := sp
    rp := rp
    dp := Rates.divisorPos t
    up := up
    cp := Rates.amplitudeCost t
    upper := ub.trans (mul_le_mul_of_nonneg_right (twice h) r.le)
    lg := Rates.logAllowance t lg
    outer := e.card h sp
    labels := fun n => (fibre e.outerMult n).trans (e.small.trans (Shifts.allowFit h))
    low := fun _ ha => (e.shared _ ha).1
    maxLong := fun a ha => by
      apply (mul_le_mul (e.shared _ ha).2 ub (Nat.cast_nonneg _) (by positivity)).trans
      change 2*S*(2*R) ≤ L
      rw [show 2*S*(2*R) = S*R*4 by ring]
      exact (mul_le_mul_of_nonneg_left (fourGuard h) (by positivity)).trans qm
    maxMean := fun _ ha => Rates.ceilingCovers (e.su h sp _ ha)
    baseUnit := base_unit p
    multiplicity := fun _ ha r => (e.mult _ ha r).trans (Shifts.allowFit h)
    valid := base_valid p
    lower := fun _ ha _ hj => (e.inner _ ha _ hj).1
    bound := fun _ ha _ hj => Nat.le_floor (e.inner _ ha _ hj).2
    unit := e.unit
    cap := Shifts.cap h (sel.small h)
    weights := fun _ ha _ hj => (e.weight _ ha _ hj).trans (Rates.weightOne t)
    periods := Shifts.periods h (sel.small h) }

#print axioms base_unit
#print axioms base_valid
#print axioms fibre
#print axioms twice
#print axioms fibreBudget
#print axioms Ranges.su
#print axioms Ranges.mult
#print axioms Ranges.card
#print axioms fourGuard
#print axioms Ranges.layout
end Gap287.G41.HB.Dilated
end
