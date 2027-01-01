import G41LogProduct
import G41LogTotals

/-! Apply the monotone comparison using the paid level of each actual
cell, including the negative rows and the empty product. -/
noncomputable section
namespace Gap287.G41.LogSwap
open Cells Price
set_option maxHeartbeats 3500000

variable {a : Row} {y : List ℕ} {V δ : ℝ}

private lemma bins {x : List ℕ} (h : ∀ b ∈ x, 4 ≤ b ∧ b ≤ 16) (hy : y ∈ pieces x) :
    ∀ i ∈ y, 80 ≤ i ∧ i < 340 := by
  induction x generalizing y with
  | nil =>
    simp only [pieces,List.mem_singleton] at hy
    simp [hy]
  | cons b x ih =>
    obtain ⟨j,hj,k⟩ := List.mem_flatMap.mp hy
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp k
    intro i hi
    rcases List.mem_cons.mp hi with rfl|m
    · have := List.mem_range.mp hj
      have := h b (.head _)
      omega
    exact ih (fun t ht => h t (.tail _ ht)) hz i m

theorem cellRange (ha : a ∈ signedRows) (hy : y ∈ pieces a.bins) :
    (∀ i ∈ y, 80 ≤ i ∧ i < 340) ∧ y.length ≤ 5 ∧
    ∀ t ∈ Set.Icc (0+(y.sum:ℝ)) ((0:ℝ)+y.sum+y.length),
      1 ≤ arg (actual a y)-t/80 ∧ arg (actual a y)-t/80 ≤ 10 := by
  obtain ⟨ok,len,_,low,ord,_⟩ := shapeBounds (List.all_eq_true.mp shape a ha)
  obtain ⟨ly,_,u⟩ := pieceBounds hy
  refine ⟨bins ?_ hy,ly.le.trans len,?_⟩
  · intro b hb
    simp only [sound,Bool.and_eq_true] at ok
    exact of_decide_eq_true (List.all_eq_true.mp ok.1.2 b hb)
  have costs : a.base.price ≤ actual a y ∧ actual a y ≤ 77734880 :=
    orderedBounds (emitted 3 a.bins y) a.base ord
  have lo : (8000000:ℝ) + 100000*((y.sum:ℝ)+y.length) ≤ actual a y := by
    exact_mod_cast (show 8000000 + 100000*(y.sum+y.length) ≤ actual a y by omega)
  have hi : (actual a y:ℝ) ≤ 77734880 := by exact_mod_cast costs.2
  intro t ht
  have p := Nat.cast_nonneg (α := ℝ) y.sum
  unfold arg
  constructor <;> linarith only [lo,hi,ht.1,ht.2,p]

theorem curveBound {C : Curves} (d : SieveLaw C) (p : Bool) {x : ℝ}
    (l : 1 ≤ x) (h : x ≤ 10) : |C.f p x| ≤ 2 := by
  have s := regular d
  have u : C.U x ≤ C.U 1 := s.anti true 1 x le_rfl l h
  have b := d.upper 1 le_rfl (by norm_num)
  have m := gapNonneg d x l h
  have n := s.low x l h
  cases p <;> simp only [Curves.f,Bool.false_eq_true,if_false,if_true,abs_le] <;>
    constructor <;> linarith only [u,b,m,n]

def charged (V : ℝ) (a : Row) (y : List ℕ) :=
  LogSwap.value V y (charge canonical (plus a) (actual a y)) 0

def unitMass (V : ℝ) (_a : Row) (y : List ℕ) :=
  LogSwap.value V y (fun _ => 1) 0

theorem chargedCell (vp : 0 < V) (src : Input V δ) (ep : 0 ≤ δ) (small : δ ≤ 1/100)
    (ha : a ∈ signedRows) (hy : y ∈ pieces a.bins) :
    |charged V a y - run y (charge canonical (plus a) (actual a y)) 0| ≤ 30*δ := by
  obtain ⟨valid,len,range⟩ := cellRange ha hy
  let f := charge canonical (plus a) (actual a y)
  have reg := regular canonicalLaw
  have fc : Continuous f :=
    (reg.cont _).comp (show Continuous (fun z : ℝ => arg (actual a y)-z/80) by fun_prop)
  have fm : MonotoneOn f (Set.Icc (0+(y.sum:ℝ)) ((0:ℝ)+y.sum+y.length)) := by
    intro s hs t ht le
    exact reg.anti _ _ _ (range t ht).1 (by linarith only [le]) (range s hs).2
  have cap (t) (ht : t ∈ Set.Icc (0+(y.sum:ℝ)) ((0:ℝ)+y.sum+y.length)) : |f t| ≤ 2 :=
    curveBound canonicalLaw _ (range t ht).1 (range t ht).2
  have l : (y.length:ℝ) ≤ 5 := by exact_mod_cast len
  exact (product (z := 0) (f := f) vp src ep small valid fc fm cap).trans
    (mul_le_mul_of_nonneg_right (by linarith only [l]) ep)

theorem unitCell (vp : 0 < V) (src : Input V δ) (ep : 0 ≤ δ) (small : δ ≤ 1/100)
    (ha : a ∈ signedRows) (hy : y ∈ pieces a.bins) :
    |unitMass V a y - run y (fun _ => 1) 0| ≤ 30*δ := by
  obtain ⟨valid,len,_⟩ := cellRange ha hy
  have l : (y.length:ℝ) ≤ 5 := by exact_mod_cast len
  exact (product (z := 0) (f := fun _ => 1) vp src ep small valid continuous_const
    (by intro _ _ _ _ _; exact le_rfl) (fun _ _ => by norm_num)).trans
      (mul_le_mul_of_nonneg_right (by linarith only [l]) ep)

#print axioms cellRange
#print axioms curveBound
#print axioms chargedCell
#print axioms unitCell
end Gap287.G41.LogSwap
