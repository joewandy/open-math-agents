import G41GroupLengths

noncomputable section G41DetectRequests

/-! Instantiate the uniform hypotheses on the two original requests.
The four choices of Boolean flags retain the original signs and
guard on the negative branch. -/
namespace Gap287.G41.Slot.Grouping
open Finset Real Rosser HB Deal
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

def directInput (a : Main.Data) (i j : ℕ) (row : Cells.Row) (y : List ℕ) (x : ℝ)
    (early u : Bool) : Input y.length :=
  ⟨a,1,i,j,Short.supportSet a i j,LogSwap.lists a.v y,x,Cells.tick (Price.actual row y),
    directEnd,early,u,Price.plus row,!Price.plus row⟩

def reverseInput (a : Main.Data) (i j : ℕ) (x : ℝ) : Input 0 :=
  ⟨a,1,i,j,Short.supportSet a i j,{[]},x,reverseLevel,reverseEnd,true,true,false,false⟩

variable {a : Main.Data} {i j l : ℕ} {row : Cells.Row} {y t : List ℕ} {x : ℝ}
    {early u : Bool}
    (g : Setup.Genuine a.b 1) (hi : i ∈ a.test.labels) (hj : j ∈ a.test.labels) (ne : i ≠ j)
    (e : Roots.Expansion a 1 i j (Short.supportSet a i j) (Short.coefficient a i j))
    (z : Center.Scale a.b.k a.v x (Setup.F a.b i) (a.b.T i a.b.r))
    (hr : row ∈ Cells.signedRows) (hy : y ∈ Price.pieces row.bins)
    (flags : Price.plus row = true → early = true ∧ u = true)

include g hi hj ne e z hr hy flags in
theorem legal_direct (big : Receipt.cut ≤ a.M) (ht : t ∈ LogSwap.lists a.v y) :
    Legal (directInput a i j row y x early u) := by
  have vp := zero_lt_one.trans_le z.height.vp
  refine ⟨g,hi,hj,ne,z,e.valid,?_,?_,?_,fun h => (flags h).2,
    (DirectTerms.certified vp hr hy ht).1.budget,(LogSwap.cellRange hr hy).2.1⟩
  · intro m hm
    have u := congrArg List.length (DirectTerms.slots vp hm hy).2.1
    rwa [List.length_map] at u
  · intro l p hp
    exact allow_direct big (Term.plain a vp) hr hy hp
  intro l T p h k
  exact recombine_marks (V:=a.v) (y:=y) h k rfl

include g hi hj ne e z in
theorem legal_reverse : Legal (reverseInput a i j x) := by
  refine ⟨g,hi,hj,ne,z,e.valid,?_,?_,?_,fun _ => rfl,?_,by decide⟩
  · intro t ht
    exact (congrArg List.length (mem_singleton.mp ht))
  · intro l p _
    exact allow_switch a 1 p
  · intro l T p _ _
    exact mem_singleton.mpr (switched a p).2
  change 0.45 ≤ reverseLevel ∧ reverseLevel ≤ 0.57158
  norm_num [reverseLevel]

include flags in
theorem negative : u = false → (!Price.plus row) = true := by
  intro h
  cases p : Price.plus row with
  | false => rfl
  | true => exact (Bool.false_ne_true (h.symm.trans (flags p).2)).elim

include hr hy flags in
theorem direct_split (vp : 0 < a.v) :
    Splittable (directInput a i j row y x early u) l := by
  intro E s p t k
  have v := Slot.direct (a:=a) (v:=1) (i:=i) (x:=x) (s:=s) (A:=E)
    (early:=early) (u:=u) (adapt:=Price.plus row) vp hr hy t (negative flags) k
  exact ⟨v.1,v.2.1⟩

include hr hy flags in
theorem direct_fit (vp : 0 < a.v) {ν : ℝ} (nu : ν ∈ Set.Icc (0.06499:ℝ) 0.33334) :
    Assignable (directInput a i j row y x early u) l ν := by
  intro E s p t k
  exact ⟨(direct_split (i:=i) (j:=j) (x:=x) hr hy flags vp E s p t k).1,
    fit_direct (a:=a) (v:=1) (i:=i) (x:=x) (s:=s) (E:=E)
      (early:=early) (u:=u) (adapt:=Price.plus row) vp hr hy t (negative flags) k nu⟩

theorem reverse_fit (vp : 0 < a.v) {ν : ℝ} (nu : ν ∈ Set.Icc (0.0588:ℝ) 0.221) :
    Assignable (reverseInput a i j x) l ν := by
  intro E s p _ k
  have v := Slot.reverse (a:=a) (v:=1) (i:=i) (x:=x) (s:=s) (A:=E) vp k
  exact ⟨v.1,v.2 _ nu.1 nu.2⟩

end Gap287.G41.Slot.Grouping
end G41DetectRequests
