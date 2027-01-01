import G41Chord
import G41DirectGrid
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Exact signed prices on the labelled cells. The contribution of a
negative numerator uses the function −L with a positive factor. -/
noncomputable section
namespace Gap287.G41.Price
open Cells
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000

/-- The repetition factor equals the product of the factorials of the
multiplicities over any finite alphabet containing the row. -/
theorem repetitions (xs : List ℕ) (keys : Finset ℕ) (h : ∀ i ∈ xs, i ∈ keys) :
    reps xs = ∏ i ∈ keys, (xs.count i).factorial := by
  induction xs with
  | nil => simp [reps]
  | cons a xs ih =>
    have ha := h _ (.head _)
    rw [reps,ih (fun i hi => h i (.tail _ hi)),
      ← Finset.mul_prod_erase _ _ ha,← Finset.mul_prod_erase _ (fun i => ((a::xs).count i).factorial) ha,
      List.count_cons_self,Nat.factorial_succ,add_comm 1,mul_assoc]
    apply congrArg (fun x => (xs.count a + 1)*x)
    apply congrArg (fun x => (xs.count a).factorial*x)
    apply Finset.prod_congr rfl
    intro i hi
    rw [List.count_cons_of_ne (Finset.mem_erase.mp hi).1.symm]

def rate (a : Row) := (a.numerator.natAbs:ℝ)/(100000000*(reps a.bins:ℝ))

def value (C : Curves) (a : Row) :=
  sumR (pieces a.bins) (fun y => run y (charge C (plus a) (actual a y)) 0)

def μ (C : Curves) (rows : List Row) :=
  sumR rows (fun a => 17*rate a*value C a)

def absolute (rows : List Row) :=
  sumR rows (fun a => rate a*logMass a.bins)

theorem normalized (C : Curves) (p : Bool) (v : ℕ) (z : ℝ) :
    charge C p v z = C.f p (17*((v:ℝ)/136000000-z/1360)) := by
  unfold charge arg
  congr 1
  ring

theorem scalePos : 0 < (scale:ℝ) := by
  have : 0 < W := by decide
  unfold scale
  positivity

theorem denPos : 0 < (den:ℝ) := by
  have h := scalePos
  have hd : 0 < D := by decide
  have hp : 0 < P := by decide
  have hs : 0 < scale := by exact_mod_cast h
  unfold den
  positivity

private lemma sumNeg {α : Type} (l : List α) (w : α → ℝ) :
    sumR l (fun x => -w x) = -sumR l w := by
  simpa using sumLeft l w (-1)

private lemma signWeigh {α : Type} (l : List α) (p : Bool) (w : α → ℕ) :
    signN p (weigh l w) = sumR l (fun x => signN p (w x)) := by
  cases p
  · simp only [signN,Bool.false_eq_true,if_false,sumCast,sumNeg]
  · exact sumCast _ _

variable {a : Row} {S : Sheet} {C : Curves} {rows : List Row}

private lemma scaleRate (e : eligible a = true) :
    (scale:ℝ) * rate a = (factor a:ℝ)*(W:ℝ)^a.bins.length := by
  obtain ⟨_,len,d,_,_,_⟩ := shapeBounds e
  have rp : 0 < reps a.bins := Nat.pos_of_dvd_of_pos d (by decide)
  have r : 0 < (reps a.bins:ℝ) := by exact_mod_cast rp
  have q : ((120/reps a.bins:ℕ):ℝ)*reps a.bins = 120 := by
    exact_mod_cast Nat.div_mul_cancel d
  have w : (W:ℝ)^5 = (W:ℝ)^(5-a.bins.length)*(W:ℝ)^a.bins.length := by
    rw [← pow_add,Nat.sub_add_cancel len]
  unfold scale rate factor
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [w,← mul_div_assoc,div_eq_iff (by positivity)]
  calc
    _ = (a.numerator.natAbs:ℝ)*((W:ℝ)^(5-a.bins.length)*(W:ℝ)^a.bins.length)*
        (100000000*120) := by ring
    _ = _ := by
      conv_lhs => rw [← q]
      ring

private lemma denRate (e : eligible a = true) :
    (den:ℝ)*rate a = (factor a:ℝ)*payScale a.bins.length := by
  simp only [den,Nat.cast_mul,Nat.cast_ofNat,payScale]
  rw [mul_assoc _ (scale:ℝ),scaleRate e]
  ring

theorem rowValue (reg : Regular C) (c : Panels C) (s : S.ok = true)
    (e : eligible a = true) :
    payScale a.bins.length * value C a ≤ signN (plus a) (core S (plus a) a) := by
  have ec := (shapeBounds e).1
  rw [value,regroup,← sumLeft,coreSound _ _ _ ec,signWeigh]
  apply sumLe
  intro x hx
  obtain ⟨good,len,lo,hi⟩ := groupedShape e hx
  rw [(groupCount a).2.1] at lo ⊢
  rw [← len]
  exact directed reg c s (plus a) (groupCount a).2.2.2 good lo hi (actual a) (fun _ => comparePaid e hx)

private lemma rowDiff (S : Sheet) (a : Row) :
    (cost S true a:ℝ) - cost S false a =
      (factor a:ℝ)*signN (plus a) (core S (plus a) a) := by
  cases h : plus a <;> simp [cost,h,signN]

private lemma rowVolume (e : eligible a = true) :
    (scale:ℝ)*(rate a*logMass a.bins) ≤ volume a := by
  obtain ⟨_,_,_,_,_,v⟩ := shapeBounds e
  have h : (W:ℝ)^a.bins.length*logMass a.bins ≤ packed 1 true a.bins := by
    rw [massSum,sumCast,← gridPieces]
    rw [← partitionMass v (by decide : 0 < 20),← sumLeft]
    apply sumLe
    intro y hy
    rw [← (gridBounds hy).1]
    exact (roundBox (gridValid (by decide) v hy)).2
  rw [← mul_assoc,scaleRate e,volume,Nat.cast_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

theorem volumeTransfer (e : rows.all eligible = true) :
    (scale:ℝ)*absolute rows ≤ weigh rows volume := by
  rw [absolute,← sumLeft,sumCast]
  exact sumLe (fun a ha => rowVolume (List.all_eq_true.mp e a ha))

theorem directTransfer (reg : Regular C) (c : Panels C) (s : S.ok = true)
    (e : rows.all eligible = true) :
    (den:ℝ)*μ C rows ≤ 17*((total S true rows:ℝ) - total S false rows) := by
  have diff : (total S true rows:ℝ) - total S false rows =
      sumR rows (fun a => (cost S true a:ℝ) - cost S false a) := by
    simp only [total,sumCast,sub_eq_add_neg,sumAdd,sumNeg]
  rw [diff,μ,← sumLeft,← sumLeft]
  apply sumLe
  intro a ha
  have ea := List.all_eq_true.mp e a ha
  have q := mul_le_mul_of_nonneg_left (rowValue reg c s ea) (Nat.cast_nonneg (α := ℝ) (factor a))
  rw [rowDiff,show (den:ℝ)*(17*rate a*value C a) = 17*((den:ℝ)*rate a)*value C a by ring,
    denRate ea]
  linarith only [q]

theorem volumeUpper (e : rows.all eligible = true)
    (v : 1000000 * weigh rows volume ≤ 3020825 * scale) :
    absolute rows ≤ 3.020825 := by
  have r := Nat.cast_le (α := ℝ) |>.mpr v
  simp only [Nat.cast_mul,Nat.cast_ofNat] at r
  apply le_of_mul_le_mul_left _ scalePos
  linarith only [volumeTransfer e,r]

theorem directUpper (reg : Regular C) (c : Panels C) (s : S.ok = true)
    (e : rows.all eligible = true)
    (v : 17*1000000*total S true rows ≤ 17*1000000*total S false rows + 3273362*den) :
    μ C rows ≤ 3.273362 := by
  have r := Nat.cast_le (α := ℝ) |>.mpr v
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at r
  apply le_of_mul_le_mul_left _ denPos
  linarith only [directTransfer reg c s e,r]

#print axioms repetitions
#print axioms normalized
#print axioms scalePos
#print axioms denPos
#print axioms rowValue
#print axioms volumeTransfer
#print axioms directTransfer
#print axioms volumeUpper
#print axioms directUpper
end Gap287.G41.Price
