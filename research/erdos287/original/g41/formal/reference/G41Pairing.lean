import G41Local
import G41RefSlots

/-! Replace the covariance at one prime by its leading pairing. The
subtracted expectation remains signed throughout this comparison. -/
noncomputable section
namespace Gap287.G41.Pairing
open Finset Real Rounding Local
open scoped Classical
set_option maxHeartbeats 2400000

variable {k : ℕ} {p : ℕ} {E : Finset ℕ}

def backup (E : Finset ℕ) (p : ℕ) (b : Option (Fin k)) : ℝ :=
  if active E b = none then factor p b else 1

def ref (E : Finset ℕ) (p : ℕ) (a b : Option (Fin k)) : ℝ :=
  if active E a = active E b then factor p a * backup E p b else 0

def delta (E : Finset ℕ) (p : ℕ) (a b : Option (Fin k)) :=
  joint E p a b - ref E p a b

theorem positive (E : Finset ℕ) (p : ℕ) (a b : Option (Fin k)) :
    0 ≤ ref E p a b := by
  simp only [ref,backup,factor]
  split_ifs <;> positivity

theorem zero (E : Finset ℕ) (p : ℕ) :
    ref E p (none : Option (Fin k)) none = 1 ∧ joint E p (none : Option (Fin k)) none = 1 := by
  simp [ref,backup,factor,active,joint,root]

theorem unmarked (p : ℕ) (a b : Option (Fin k)) : joint ∅ p a b = avg p a b := by
  cases a <;> cases b <;>
    simp [joint,active,root,factor,avg]
  split_ifs <;> ring

theorem reduce (k : ℕ) (V : ℝ) (R : ℕ) (l r : Option ℕ) :
    Local.model k V R ∅ l r = Rounding.model k V R l r := by
  simp only [Local.model,Rounding.model,unmarked]

theorem leaf (E : Finset ℕ) (p : ℕ) (a : Option (Fin k)) (h : active E a ≠ none) :
    factor p a = 1/(p:ℝ) := by
  cases a
  · exact (h rfl).elim
  · simp [factor]

theorem primeCost {x d : ℝ} (x4 : 4 ≤ x) (d0 : 0 ≤ d) (d2 : d ≤ 2) :
    |1/(x-d)-1/x| ≤ 4/x^2 ∧ 1/(x-d) ≤ 2/x ∧ 0 < 1/(x-d) := by
  have xp : 0 < x := by linarith
  have xd : 0 < x-d := by linarith
  rw [abs_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le xd (sub_le_self x d0)))]
  refine ⟨?_,?_,by positivity⟩ <;> field_simp <;> nlinarith

theorem bound (ec : E.card ≤ 2) (pp : 4 ≤ p) (a b : Option (Fin k)) :
    |delta E p a b| ≤ 10/(p:ℝ)^2 := by
  have four : (4:ℝ) ≤ p := by exact_mod_cast pp
  have xp : 0 < (p:ℝ) := by linarith
  have ec' : (E.card:ℝ) ≤ 2 := by exact_mod_cast ec
  obtain ⟨dd,u,q⟩ := primeCost four (Nat.cast_nonneg _) ec'
  have le (t : Option (Fin k)) : factor p t ≤ 1 := by
    unfold factor
    split
    · exact le_rfl
    · exact (div_le_iff₀ xp).mpr (by linarith)
  have nn (t : Option (Fin k)) : 0 ≤ factor p t := by unfold factor;split <;> positivity
  have direct : 1/(p:ℝ)*(1/(p:ℝ)) = 1/(p:ℝ)^2 := by ring
  have basic : (0:ℝ) < 1/(p:ℝ)^2 := by positivity
  have small := mul_le_mul_of_nonneg_left u (show (0:ℝ) ≤ 1/p by positivity)
  have large := mul_pos (show (0:ℝ) < 1/p by positivity) q
  rw [show (4:ℝ)/(p:ℝ)^2 = 4*(1/(p:ℝ)^2) by ring] at dd
  rw [show 1/(p:ℝ)*(2/(p:ℝ)) = 2*(1/(p:ℝ)^2) by ring] at small
  rw [show (10:ℝ)/(p:ℝ)^2 = 10*(1/(p:ℝ)^2) by ring]
  by_cases ha : active E a = none
  · by_cases hb : active E b = none
    · simp [delta,joint,ref,root,backup,ha,hb]
    · simp only [delta,joint,ref,root,ha,hb,Ne.symm hb,if_true,if_false,leaf E p b hb]
      rw [abs_le]
      have bnd := abs_le.mp dd
      constructor <;> linarith only [mul_le_mul_of_nonneg_left bnd.1 (nn a),
        mul_le_mul_of_nonneg_left bnd.2 (nn a),mul_le_mul_of_nonneg_right (le a) basic.le,basic]
  · by_cases hb : active E b = none
    · simp only [delta,joint,ref,root,ha,hb,if_true,if_false,leaf E p a ha]
      rw [abs_le]
      have bnd := abs_le.mp dd
      constructor <;> linarith only [mul_le_mul_of_nonneg_left bnd.1 (nn b),
        mul_le_mul_of_nonneg_left bnd.2 (nn b),mul_le_mul_of_nonneg_right (le b) basic.le,basic]
    · simp only [delta,joint,ref,backup,root,ha,hb,if_false,leaf E p a ha,leaf E p b hb]
      obtain ⟨dl,du⟩ := abs_le.mp dd
      split <;> rw [abs_le] <;> constructor <;> linarith only [dl,du,small,large,basic,direct]

variable {m n : Slots.Row k} {P H T : Finset ℕ}

def piece (H : Finset ℕ) (m : Slots.Row k) : Slots.Row k :=
  fun i => ∏ p ∈ H, if owner m p = some i then p else 1

theorem restore (sq : Squarefree (∏ i, m i)) (hs : support m ⊆ P) (pr : ∀ p ∈ P, Nat.Prime p) :
    piece P m = m := by
  funext i
  rw [piece,← prod_filter,← recover sq i]
  refine prod_congr ?_ (fun _ _ => rfl)
  ext p
  simp only [mem_filter]
  exact ⟨fun ⟨hp,x⟩ => ⟨(mem_support sq).mpr ⟨pr p hp,i,(owner_iff sq (pr p hp)).mp x⟩,x⟩,
    fun h => ⟨hs h.1,h.2⟩⟩

theorem multiply (m : Slots.Row k) (sub : T ⊆ P) (i : Fin k) :
    piece T m i * piece (P \ T) m i = piece P m i := by
  unfold piece
  rw [mul_comm,prod_sdiff sub]

theorem extract (h : H ⊆ P) (m : Slots.Row k) (i : Fin k) :
    piece H m i ∣ piece P m i := by
  exact ⟨_,(multiply m h i).symm⟩

theorem agrees (good : ∀ p ∈ H, active E (owner m p) = active E (owner n p))
    (i : Fin k) (hi : i.val ∉ E) : piece H m i = piece H n i := by
  unfold piece
  apply prod_congr rfl
  intro p hp
  have e (a : Option (Fin k)) : active E a = some i ↔ a = some i := by
    cases a with
    | none => simp [active]
    | some j =>
      by_cases h : j.val ∈ E
      · have ne : j ≠ i := by rintro rfl;exact hi h
        simp [active,h,ne]
      · simp [active,h]
  simp only [← e (owner m p),good p hp,e (owner n p)]

def aligned (E H : Finset ℕ) (m n : Slots.Row k) : Prop :=
  ∀ p ∈ H, active E (owner m p) = active E (owner n p)

theorem merge (good : aligned E H m n) :
    Slots.left (Slots.pack E (piece H m) (piece H n)) = piece H m ∧
    Slots.right E (Slots.pack E (piece H m) (piece H n)) = piece H n := by
  refine ⟨rfl,?_⟩
  funext i
  by_cases h : i.val ∈ E
  · simp [Slots.right,Slots.pack,h]
  · simpa only [Slots.right,Slots.pack,decide_eq_false h,Bool.false_eq_true,if_false]
      using agrees good i h

def primePair (E H : Finset ℕ) (m n : Slots.Row k) :=
  ∏ p ∈ H, ref E p (owner m p) (owner n p)

theorem unaligned (bad : ¬aligned E H m n) : primePair E H m n = 0 := by
  unfold aligned at bad
  push Not at bad
  obtain ⟨p,hp,ne⟩ := bad
  exact prod_eq_zero hp (by simp [ref,ne])

theorem agreeFull (sq : Squarefree (∏ i, m i)) (sq' : Squarefree (∏ i, n i))
    (hs : support m ⊆ P) (ht : support n ⊆ P) (pr : ∀ p ∈ P, Nat.Prime p)
    (good : aligned E P m n) (i : Fin k) (hi : i.val ∉ E) : m i = n i := by
  simpa only [restore sq hs pr,restore sq' ht pr] using agrees good i hi

theorem fullAligned (sq : Squarefree (∏ i, m i)) (sq' : Squarefree (∏ i, n i))
    (pr : ∀ p ∈ P, Nat.Prime p) (good : ∀ i : Fin k, i.val ∉ E → m i = n i) :
    aligned E P m n := by
  intro p hp
  have test (z : Option (Fin k)) (i : Fin k) :
      active E z = some i ↔ i.val ∉ E ∧ z = some i := by
    cases z with
    | none => simp [active]
    | some j =>
      by_cases h : j.val ∈ E
      · by_cases t : i = j
        · subst i;simp [active,h]
        · simp [active,h,Ne.symm t]
      · by_cases t : i = j
        · subst i;simp [active,h]
        · simp [active,h,Ne.symm t]
  have agree (i : Fin k) : active E (owner m p) = some i ↔ active E (owner n p) = some i := by
    rw [test,test,owner_iff sq (pr p hp),owner_iff sq' (pr p hp)]
    exact and_congr_right fun hi => by rw [good i hi]
  cases e : active E (owner m p) with
  | some i => exact ((agree i).mp e).symm
  | none =>
    cases f : active E (owner n p) with
    | some j => exact e.symm.trans ((agree j).mpr f)
    | none => rfl

theorem priceOne (a : Option (Fin k)) (p : ℕ) :
    factor p a = 1/((∏ i : Fin k, if a = some i then p else 1 : ℕ):ℝ) := by
  cases a with
  | none => simp [factor]
  | some i => simp [factor]

theorem priceTwo (E : Finset ℕ) (a : Option (Fin k)) (p : ℕ) :
    backup E p a = 1/((∏ i : Fin k, if i.val ∈ E then
      (if a = some i then p else 1) else 1 : ℕ):ℝ) := by
  cases a with
  | none => simp [factor,backup,active]
  | some i =>
    have e (j : Fin k) :
        (if j.val ∈ E then (if some i = some j then p else 1) else 1) =
        (if i = j then (if i.val ∈ E then p else 1) else 1) := by
      by_cases h : i = j
      · subst j;simp
      · simp [h]
    simp only [e]
    by_cases h : i.val ∈ E <;> simp [factor,backup,active,h]

theorem price (good : aligned E H m n) :
    primePair E H m n = 1/((∏ t, Slots.pack E (piece H m) (piece H n) t:ℕ):ℝ) := by
  have one : (∏ p ∈ H, factor p (owner m p)) = 1/((∏ i, piece H m i:ℕ):ℝ) := by
    simp only [priceOne,prod_div_distrib,prod_const_one,piece,← Nat.cast_prod]
    rw [prod_comm]
  have two : (∏ p ∈ H, backup E p (owner n p)) =
      1/((∏ i, if i.val ∈ E then piece H n i else 1:ℕ):ℝ) := by
    simp only [priceTwo,prod_div_distrib,prod_const_one,piece,← Nat.cast_prod]
    rw [prod_comm]
    congr 2
    apply prod_congr rfl
    intro i _
    by_cases h : i.val ∈ E <;> simp [h]
  unfold primePair ref
  rw [prod_congr (s₂ := H) (g := fun p => factor p (owner m p) * backup E p (owner n p))
      rfl (fun p hp => if_pos (good p hp)),
    prod_mul_distrib,one,two,div_mul_div_comm,one_mul,Fintype.prod_prod_type]
  simp only [Fintype.prod_bool,Slots.pack,if_true,Bool.false_eq_true,if_false]
  rw [prod_mul_distrib,Nat.cast_mul,mul_comm]

#print axioms positive
#print axioms zero
#print axioms unmarked
#print axioms reduce
#print axioms leaf
#print axioms primeCost
#print axioms bound
#print axioms restore
#print axioms multiply
#print axioms extract
#print axioms agrees
#print axioms merge
#print axioms unaligned
#print axioms agreeFull
#print axioms fullAligned
#print axioms priceOne
#print axioms priceTwo
#print axioms price
end Gap287.G41.Pairing
