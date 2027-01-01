import G41ClassicalGate
import G41TermScale
import G41ClassicalActual

/-! Coordinates for marked lists and Rosser words. The variable end
of the positive direct term imposes no extra mixed comparison. Its
first cubic test and decreasing order already give the tighter end. -/
noncomputable section
namespace Gap287.G41.Slot
open Finset Real Rosser
open scoped Classical
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

variable {m l v : ℕ} {a : Main.Data} {V z d b : ℝ} {early u adapt : Bool}
  {s t : List ℕ} {p : Pos m l → ℕ}

theorem ofFn_atoms (V : ℝ) (y h : Fin m → ℕ) :
    List.ofFn h ∈ LogSwap.lists V (List.ofFn y) ↔
      ∀ i, h i ∈ LogSwap.atom V (y i) := by
  induction m with
  | zero => simp [LogSwap.lists]
  | succ m ih =>
    rw [List.ofFn_succ,List.ofFn_succ,LogSwap.memLists,Fin.forall_fin_succ,ih]

theorem marks_spec (V : ℝ) (y : Fin m → ℕ) (p : Pos m l → ℕ) :
    primes p ∈ LogSwap.lists V (List.ofFn y) ↔
      ∀ i, p (.mark i) ∈ LogSwap.atom V (y i) := by
  rw [primes,marks,List.map_ofFn,ofFn_atoms]
  rfl

theorem late_spec (p : Pos m l → ℕ) (S : Finset ℕ) :
    (∀ q ∈ late p, q ∈ S) ↔ ∀ i, p (.long i) ∈ S := by
  simp [late,longs,List.map_ofFn]

theorem logs_sum (V : ℝ) (t : List ℕ) :
    (Draws.logs V t).sum = (t.map lg).sum / V := by
  induction t with
  | nil => simp [Draws.logs]
  | cons q t ih =>
    rw [show Draws.logs V (q::t) = lg q / V :: Draws.logs V t by rfl,
        List.sum_cons,ih,List.map_cons,List.sum_cons,add_div]

theorem level_eq (V : ℝ) (r : Cells.Row) (y : List ℕ) (p : Pos m l → ℕ) :
    level V (Cells.tick (Price.actual r y)) p = DirectTerms.level V r y (primes p) := by
  rw [DirectTerms.level,logs_sum]
  rfl

def top (z d : ℝ) (adapt : Bool) := if adapt then min z (d/2) else z

theorem top_le (z d : ℝ) (adapt : Bool) : top z d adapt ≤ z := by
  rw [top]
  split
  · exact min_le_left ..
  exact le_rfl

def request (V b z : ℝ) (early u adapt : Bool) (p : Pos m l → ℕ) : Term.Request :=
  ⟨top z (level V b p) adapt,level V b p,early,u⟩

theorem large_end (vp : 0 < a.v) (h : t ∈ rules (Partner.L a v (top z d adapt)) u (d*a.v)) :
    ∀ q ∈ t, q ∈ Partner.L a v z := by
  intro q hq
  obtain ⟨pr,lo,ne,sm,hi⟩ := blockSpec.mp ((ruleSpec.mp h).1 _ hq)
  exact blockSpec.mpr ⟨pr,lo,ne,sm,hi.trans_le
    (mul_le_mul_of_nonneg_right (top_le _ _ _) vp.le)⟩

theorem tighten {D : ℝ} (ord : t.Pairwise (· > ·)) (leg : legal true D t)
    (pr : ∀ q ∈ t, q.Prime) : ∀ q ∈ t, 2 * lg q < D := by
  cases t with
  | nil => simp
  | cons q t =>
    have h : 3 * lg q < D := (show true = false ∨ 3*lg q < D from leg.1).resolve_left (by decide)
    have nn : 0 ≤ lg q := log_nonneg (by exact_mod_cast (pr _ List.mem_cons_self).one_lt.le)
    intro r hr
    have le : r ≤ q := by
      rcases List.mem_cons.mp hr with rfl|h'
      · exact le_rfl
      exact ((List.pairwise_cons.mp ord).1 _ h').le
    have e : lg r ≤ lg q := log_le_log (Nat.cast_pos.mpr (pr _ hr).pos) (Nat.cast_le.mpr le)
    linarith only [h,nn,e]

theorem late_rule (vp : 0 < a.v) (up : adapt = true → u = true)
    (sub : ∀ q ∈ t, q ∈ Partner.L a v z) :
    t ∈ rules (Partner.L a v (top z d adapt)) u (d*a.v) ↔
      t.Pairwise (· > ·) ∧ legal u (d*a.v) t := by
  rw [ruleSpec]
  refine and_iff_right_of_imp ?_
  rintro ⟨ord,leg⟩ q hq
  obtain ⟨pr,lo,ne,sm,hi⟩ := blockSpec.mp (sub _ hq)
  refine blockSpec.mpr ⟨pr,lo,ne,sm,?_⟩
  rw [top]
  split
  · rename_i eq
    rw [up eq] at leg
    have cut := tighten ord leg (fun i h => (blockSpec.mp (sub _ h)).1) q hq
    rw [← div_lt_iff₀ vp,lt_min_iff]
    exact ⟨(div_lt_iff₀ vp).mpr hi,(div_lt_iff₀ vp).mpr (by linarith only [cut])⟩
  exact hi

theorem words_spec (vp : 0 < a.v) (A : Roots.Assignment)
    (up : adapt = true → u = true)
    (sub : ∀ i, p (.long i) ∈ Partner.L a v z) :
    (s,late p) ∈ Term.words a v (request a.v b z early u adapt p) A ↔
      (s ∈ rules (Partner.S a v) early (shortLevel a.v) ∧ Disjoint (A.image Prod.fst) s.toFinset)
      ∧ (late p).Pairwise (· > ·) ∧ legal u (level a.v b p * a.v) (late p) := by
  rw [Term.words,Word.pairs,mem_product,mem_filter,request]
  exact and_congr_right fun _ => late_rule vp up ((late_spec _ _).mpr sub)

theorem permitted {i j : ℕ} {A : Roots.Assignment}
    (vp : 0 < a.v)
    (h : (s,late p) ∈ Term.words a v (request a.v b z early u adapt p) A)
    (ok : Roots.Valid a v i j A) :
    (∀ r, p (.long r) ∈ Partner.L a v z) ∧
      (s ∈ rules (Partner.S a v) early (shortLevel a.v)) ∧
      (Smooth.auxMod A).Coprime s.prod := by
  obtain ⟨sh,hl⟩ := mem_product.mp h
  obtain ⟨hs,dis⟩ := mem_filter.mp sh
  refine ⟨(late_spec _ _).mp (large_end vp hl),hs,?_⟩
  rw [Smooth.auxMod,Nat.coprime_prod_left_iff]
  intro q hq
  rw [show s.prod = ∏ r ∈ s.toFinset, r by
    simpa using (List.prod_toFinset (fun n : ℕ => n) (Word.unique hs)).symm]
  exact Nat.coprime_prod_right_iff.mpr fun r hr =>
    (Nat.coprime_primes (blockSpec.mp (Word.projected ok hq)).1
      (blockSpec.mp ((ruleSpec.mp hs).1 _ (List.mem_toFinset.mp hr))).1).mpr
        fun e => disjoint_left.mp dis hq (e.symm ▸ hr)

#print axioms marks_spec
#print axioms late_rule
#print axioms words_spec
#print axioms permitted
end Gap287.G41.Slot
end
