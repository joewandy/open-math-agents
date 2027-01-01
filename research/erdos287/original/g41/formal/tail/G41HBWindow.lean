import G41HBFactor
import Mathlib.Data.Finset.SymmDiff
import Erdos287.RootDistributionReduction.TypeIProductWindow

/-! Exact removal of product cutoffs for bounds stable under real
separate masks. Signs recover equality of two integer labels, and
recursion on binary digits recovers strict comparison. -/
noncomputable section
namespace Gap287.G41.HB
open Finset Real
open scoped Classical ArithmeticFunction symmDiff
set_option maxHeartbeats 2200000

def signAt (S : Finset ℕ) (k : ℕ) : ℝ := if k ∈ S then 1 else -1

theorem signAbs (S : Finset ℕ) (k : ℕ) : |signAt S k| = 1 := by
  unfold signAt
  split <;> norm_num

theorem equalLabel {A : Finset ℕ} {k : ℕ} (hk : k ∈ A) (l : ℕ) :
    (∑ S ∈ A.powerset, signAt S k * signAt S l) =
      if k = l then (A.powerset.card:ℝ) else 0 := by
  by_cases h : k = l
  · subst l
    have sq (S : Finset ℕ) : signAt S k * signAt S k = 1 := by
      unfold signAt
      split <;> norm_num
    simp [sq]
  rw [ite_eq_right h]
  have flip (S : Finset ℕ) : k ∈ S ∆ {k} ↔ k ∉ S := by simp [mem_symmDiff]
  have same (S : Finset ℕ) : l ∈ S ∆ {k} ↔ l ∈ S := by simp [mem_symmDiff,Ne.symm h]
  apply sum_involution (fun S _ => S ∆ {k})
  · intro S _
    simp only [signAt,flip,same,ite_not]
    split <;> ring
  · intro S _ _ e
    have c := flip S
    rw [e] at c
    by_cases z : k ∈ S
    · exact (c.mp z) z
    exact z (c.mpr z)
  · intro S _
    rw [symmDiff_assoc,symmDiff_self,symmDiff_bot]
  intro S hs
  exact mem_powerset.mpr (symmDiff_subset_union.trans
    (union_subset (mem_powerset.mp hs) (singleton_subset_iff.mpr hk)))

def RectBound (P Q : Finset ℕ) (F : ℕ → ℕ → ℝ) (A : ℝ) : Prop :=
  ∀ a b : ℕ → ℝ, (∀ i, |a i| ≤ 1) → (∀ i, |b i| ≤ 1) →
    |∑ u ∈ P, ∑ v ∈ Q, a u * b v * F u v| ≤ A

/-- A matching-label test is a finite average of products of signs. -/
theorem exactLabels (P Q : Finset ℕ) (f g : ℕ → ℕ)
    (a b : ℕ → ℝ) (F : ℕ → ℕ → ℝ) :
    ((P.image f).powerset.card:ℝ) *
      (∑ u ∈ P, ∑ v ∈ Q, if f u = g v then a u * b v * F u v else 0) =
    ∑ S ∈ (P.image f).powerset, ∑ u ∈ P, ∑ v ∈ Q,
      (a u * signAt S (f u)) * (b v * signAt S (g v)) * F u v := by
  rw [mul_sum,sum_comm (s := (P.image f).powerset)]
  refine sum_congr rfl fun u hu => ?_
  rw [mul_sum,sum_comm (s := (P.image f).powerset)]
  refine sum_congr rfl fun v _ => ?_
  calc
    _ = (∑ S ∈ (P.image f).powerset, signAt S (f u) * signAt S (g v)) *
        (a u * b v * F u v) := by
      rw [equalLabel (mem_image_of_mem f hu)]
      split <;> simp
    _ = _ := by
      rw [sum_mul]
      exact sum_congr rfl fun S _ => by ring

variable {P Q : Finset ℕ} {F : ℕ → ℕ → ℝ} {A : ℝ}

theorem labels (h : RectBound P Q F A) (f g : ℕ → ℕ) (a b : ℕ → ℝ)
    (ha : ∀ i, |a i| ≤ 1) (hb : ∀ i, |b i| ≤ 1) :
    |∑ u ∈ P, ∑ v ∈ Q, if f u = g v then a u * b v * F u v else 0| ≤ A := by
  have c : 0 < ((P.image f).powerset.card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨∅,mem_powerset.mpr (empty_subset _)⟩)
  apply le_of_mul_le_mul_left _ c
  rw [← abs_of_pos c,← abs_mul,exactLabels,abs_of_pos c]
  apply (abs_sum_le_sum_abs _ _).trans
  have each (S : Finset ℕ) (_ : S ∈ (P.image f).powerset) :
      |∑ u ∈ P, ∑ v ∈ Q,
        (a u * signAt S (f u)) * (b v * signAt S (g v)) * F u v| ≤ A :=
    h (fun u => a u * signAt S (f u)) (fun v => b v * signAt S (g v))
      (fun u => by rw [abs_mul,signAbs,mul_one]; exact ha u)
      (fun v => by rw [abs_mul,signAbs,mul_one]; exact hb v)
  exact (sum_le_sum each).trans_eq (by rw [sum_const,nsmul_eq_mul])

/-- One comparison digit, with exact lower tie-breaking. -/
theorem peel (a b : ℕ) (z : ℝ) :
    (if a < b then z else 0) =
    (if a/2 < b/2 then z else 0) +
    (if a/2 = b/2 then (if a%2 = 0 then (1:ℝ) else 0) *
      (if b%2 = 1 then (1:ℝ) else 0) * z else 0) := by
  split_ifs <;> first | omega | ring

/-- Comparison against ranks below 2^d costs at most d separate
masked bounds, independent of the size of f. -/
theorem ranked (h : RectBound P Q F A) (d : ℕ) (f g : ℕ → ℕ)
    (hg : ∀ v ∈ Q, g v < 2^d) :
    |∑ u ∈ P, ∑ v ∈ Q, if f u < g v then F u v else 0| ≤ d * A := by
  induction d generalizing f g with
  | zero =>
    have z : (∑ u ∈ P, ∑ v ∈ Q, if f u < g v then F u v else 0) = 0 := by
      refine sum_eq_zero fun u _ => sum_eq_zero fun v hv => ?_
      have a := hg v hv
      rw [pow_zero] at a
      exact ite_eq_right (by omega)
    rw [z,abs_zero,Nat.cast_zero,zero_mul]
  | succ d ih =>
    have lo := ih (fun u => f u / 2) (fun v => g v / 2) (fun v hv => by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
      simpa only [pow_succ] using hg v hv)
    have hi := labels h (fun u => f u / 2) (fun v => g v / 2)
      (fun u => if f u % 2 = 0 then 1 else 0) (fun v => if g v % 2 = 1 then 1 else 0)
      (fun _ => by split <;> norm_num) (fun _ => by split <;> norm_num)
    have eq (u v : ℕ) := peel (f u) (g v) (F u v)
    simp_rw [eq,sum_add_distrib]
    rw [Nat.cast_succ,add_mul,one_mul]
    exact (abs_add_le _ _).trans (add_le_add lo hi)

/-- A sharp product threshold uses the rank ⌊N/v⌋ + 1. -/
theorem threshold (h : RectBound P Q F A) (hq : ∀ v ∈ Q, 0 < v)
    {N d : ℕ} (hd : N+1 < 2^d) :
    |∑ u ∈ P, ∑ v ∈ Q, if u*v ≤ N then F u v else 0| ≤ d * A := by
  have r := ranked h d id (fun v => N/v+1)
    (fun v _ => (Nat.add_le_add_right (Nat.div_le_self N v) 1).trans_lt hd)
  have eq : (∑ u ∈ P, ∑ v ∈ Q, if u*v ≤ N then F u v else 0) =
      ∑ u ∈ P, ∑ v ∈ Q, if id u < N/v+1 then F u v else 0 := by
    refine sum_congr rfl fun u _ => sum_congr rfl fun v hv => ?_
    simp only [id_eq,Nat.lt_add_one_iff,Nat.le_div_iff_mul_le (hq v hv)]
  rw [eq]
  exact r

def digits (x : ℝ) := Nat.log 2 (⌊x⌋₊+1) + 1

theorem digits_le {x : ℝ} (hx : 1 ≤ x) : digits x ≤ Nat.log 2 ⌊x⌋₊ + 2 := by
  have p := Nat.floor_pos.mpr hx
  have z : ⌊x⌋₊ + 1 ≤ ⌊x⌋₊ * 2 := by omega
  have l : Nat.log 2 (⌊x⌋₊ + 1) ≤ Nat.log 2 (⌊x⌋₊ * 2) := Nat.log_mono_right z
  rw [Nat.log_mul_base (by decide) p.ne'] at l
  exact Nat.add_le_add_right l 1

theorem removeEnds (h : RectBound P Q F A) (hp : ∀ u ∈ P, 0 < u)
    (hq : ∀ v ∈ Q, 0 < v) (x Y : ℝ) (hy : 0 ≤ Y) :
    |∑ u ∈ P, ∑ v ∈ Q, if u*v ∈ span x Y then F u v else 0| ≤
      (2:ℝ) * digits x * A := by
  let N := ⌊x⌋₊
  let M := min N ⌊256*Y⌋₊
  have d : N+1 < 2^digits x := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  have dm : M+1 < 2^digits x := (Nat.add_le_add_right (min_le_left _ _) 1).trans_lt d
  have eq : (∑ u ∈ P, ∑ v ∈ Q, if u*v ∈ span x Y then F u v else 0) =
      (∑ u ∈ P, ∑ v ∈ Q, if u*v ≤ N then F u v else 0) -
      (∑ u ∈ P, ∑ v ∈ Q, if u*v ≤ M then F u v else 0) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun u hu => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun v hv => ?_
    have p : 1 ≤ u*v := Nat.mul_pos (hp u hu) (hq v hv)
    simp only [span,mem_filter,mem_Icc,← Nat.floor_lt (by positivity : 0 ≤ 256*Y)]
    unfold M N
    split_ifs <;> first | omega | ring
  rw [eq,two_mul,add_mul]
  exact (abs_sub _ _).trans (add_le_add (threshold h hq d) (threshold h hq dm))

/-- The endpoint-free price on a single rectangle. -/
def Separate (x : ℝ) (j : ℕ) (b : Box x j) (K : ℕ → ℝ) (A : ℝ) : Prop :=
  RectBound (side b (outer j b)) (side b (outer j b)ᶜ)
    (fun u v => left x j b u * right x j b v * K (u*v)) A

theorem separated {x Y : ℝ} (hy : 0 ≤ Y) {j : ℕ} {b : Box x j} {K : ℕ → ℝ}
    (h : Separate x j b K A) : |term x Y j b K| ≤ (2:ℝ) * digits x * A := by
  have a := removeEnds h (fun _ hu => positive hu) (fun _ hv => positive hv) x Y hy
  simpa only [term,test,mul_ite,mul_zero] using a

/-- For Type I a different option retains the unit/logarithm on the
whole moving interval, with its exact integer endpoints. -/
theorem typeIWindow {x Y : ℝ} (hy : 0 ≤ Y) {j : ℕ} {b : Box x j}
    (h : TypeI x j b) (K : ℕ → ℝ) :
    ∃ i : Slot x j, outer j b = {i} ∧ j ≤ i.val ∧ 0.465 ≤ exponent b i ∧
    term x Y j b K =
      ∑ v ∈ side b (outer j b)ᶜ, right x j b v *
        ∑ u ∈ Ioc (max (2^b i - 1) (⌊256*Y⌋₊/v))
          (min (2^(b i+1)-1) (⌊x⌋₊/v)),
          (if i.val = j + (j - 1) then log u else 1) * K (u*v) := by
  obtain ⟨i,oi,ji,e,sm⟩ := h
  refine ⟨i,oi,ji,e,?_⟩
  have eq : side b (outer j b) = Ioc (2^b i - 1) (2^(b i+1)-1) := by
    rw [oi,side,Erdos287.PairPrimeMoment.boxSelectedLower,prod_singleton,prod_singleton]
    ext u
    rw [mem_Icc,mem_Ioc]
    have := Nat.two_pow_pos (b i)
    omega
  unfold term
  rw [sum_comm]
  refine sum_congr rfl fun v hv => ?_
  have vp := positive hv
  rw [← Erdos287.PairPrimeMoment.Ioc_filter_product _ _ _ _ v vp,
    sum_filter,mul_sum,← eq]
  refine sum_congr rfl fun u hu => ?_
  have pos : 1 ≤ u*v := Nat.mul_pos (positive hu) vp
  have mem : u*v ∈ span x Y ↔ u*v ∈ Ioc ⌊256*Y⌋₊ ⌊x⌋₊ := by
    rw [span,mem_filter,mem_Icc,mem_Ioc,Nat.floor_lt (by positivity : 0 ≤ 256*Y)]
    tauto
  simp only [(sm _ hu).2,test,mem]
  split_ifs <;> ring

/-- A single-bound form with exact Type I and masked Type II. -/
theorem reductionMasked {x Y : ℝ} (hx : 1 < x) (hlog : 1000 ≤ log x) (hY : x^(0.99:ℝ) ≤ Y)
    (K : ℕ → ℝ) (ha : 0 ≤ A)
    (hI : ∀ j : ℕ, 1 ≤ j → j ≤ 4 → ∀ b ∈ active x Y j, TypeI x j b →
      |term x Y j b K| ≤ (2:ℝ) * digits x * A)
    (hII : ∀ j : ℕ, 1 ≤ j → j ≤ 4 → ∀ b ∈ active x Y j, TypeII x j b → Separate x j b K A) :
    |∑ n ∈ Icc 1 ⌊x⌋₊, Λ n * K n| ≤
      log x * (∑ n ∈ Icc 1 ⌊256*Y⌋₊, |K n|) + 15 * scaleCount x * ((2:ℝ) * digits x * A) := by
  have hy := (rpow_nonneg (zero_le_one.trans hx.le) _).trans hY
  refine reductionL1 hx hlog hY K (by positivity) hI ?_
  exact fun j hj hj4 b hb ht => separated hy (hII j hj hj4 b hb ht)

/-- A taper changing only a prescribed band pays for it once on the
actual von Mangoldt sum, before any triangle inequality over boxes. -/
theorem taper {x : ℝ} (hx : 1 ≤ x) (Y : ℝ) (K w : ℕ → ℝ) (B : Finset ℕ)
    (hw : ∀ n ∈ span x Y, w n ∈ Set.Icc (0:ℝ) 1)
    (hb : ∀ n ∈ span x Y, n ∉ B → w n = 1) :
    |signed x Y K - signed x Y (fun n => w n * K n)| ≤ log x * ∑ n ∈ B, |K n| := by
  rw [← above,← above,← sum_sub_distrib]
  have e : (∑ n ∈ span x Y, (Λ n * K n - Λ n * (w n * K n))) =
      ∑ n ∈ span x Y ∩ B, (Λ n * K n - Λ n * (w n * K n)) := by
    symm
    apply sum_subset inter_subset_left
    intro n hn notin
    rw [hb n hn (fun c => notin (mem_inter.mpr ⟨hn,c⟩)),one_mul,sub_self]
  rw [e]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ n ∈ span x Y ∩ B, log x * |K n| := by
      refine sum_le_sum fun n hn => ?_
      have ht := (mem_inter.mp hn).1
      have l := (hw n ht).1
      have r := (hw n ht).2
      obtain ⟨g,u⟩ := mem_Icc.mp (mem_filter.mp ht).1
      have le : Λ n ≤ log x := ArithmeticFunction.vonMangoldt_le_log.trans
        (log_le_log (Nat.cast_pos.mpr g)
          ((Nat.cast_le.mpr u).trans (Nat.floor_le (zero_le_one.trans hx))))
      have p : Λ n * (1 - w n) ≤ log x :=
        (mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (sub_le_self _ l)).trans le
      rw [show Λ n * K n - Λ n * (w n * K n) = Λ n * (1-w n) * K n by ring,
          abs_mul,abs_of_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (sub_nonneg.mpr r))]
      exact mul_le_mul_of_nonneg_right p (abs_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => abs_nonneg _))
        (log_nonneg hx)

theorem tapered {x : ℝ} (hx : 1 ≤ x) (Y : ℝ) (K w : ℕ → ℝ) (B : Finset ℕ)
    (hw : ∀ n ∈ span x Y, w n ∈ Set.Icc (0:ℝ) 1)
    (hb : ∀ n ∈ span x Y, n ∉ B → w n = 1) :
    |∑ n ∈ Icc 1 ⌊x⌋₊, Λ n * K n| ≤
      log x * ((∑ n ∈ Icc 1 ⌊256*Y⌋₊, |K n|) + ∑ n ∈ B, |K n|) +
        |signed x Y (fun n => w n * K n)| := by
  rw [decomposition x Y,mul_add,add_assoc]
  apply (abs_add_le _ _).trans
  refine add_le_add (smallL1 hx Y K) ?_
  have h := abs_sub_le (signed x Y K) (signed x Y (fun n => w n * K n)) 0
  rw [sub_zero,sub_zero] at h
  exact h.trans (add_le_add (taper hx Y K w B hw hb) le_rfl)

#print axioms taper
#print axioms tapered
#print axioms equalLabel
#print axioms exactLabels
#print axioms ranked
#print axioms threshold
#print axioms digits_le
#print axioms removeEnds
#print axioms separated
#print axioms typeIWindow
#print axioms reductionMasked
end Gap287.G41.HB
end
