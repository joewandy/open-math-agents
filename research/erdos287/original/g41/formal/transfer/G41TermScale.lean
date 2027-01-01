import G41EndpointSums

/-! Exact normalization for the prime and product sides and the
admissible range of every marked prime in the signed table. -/
noncomputable section
namespace Gap287.G41.Term
open Finset Real Rosser LogSwap
open scoped Classical
set_option maxHeartbeats 2900000

variable {b : Forms} {M v i j : ℕ} {a : Main.Data} {q : Request}
variable {t y : List ℕ} {r : Cells.Row}

theorem primeScale (s : Setup.Genuine b v)
    (big : Family.threshold (Family.exponent 4083 4079) ≤ M)
    (hi : i ∈ range b.k) :
    let a := Progression.data M s
    (a.test.w / a.v) * width a i id = scale a := by
  intro a
  have g : width a i id = Length.mass b M / a.w := by
    change (Setup.x b M i 2.999 - Setup.x b M i 2.997)/((Setup.F b i).totient:ℝ) =
      Length.mass b M / _
    rw [s.intervalMass hi,s.densities.1]
    rfl
  have mp : 0 < Length.mass b M := by
    have xp := Length.endpoint b (M:=M) (by have := Forms.large big;omega)
    have wp : 0 < (b.W:ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) s.interval.2)
    unfold Length.mass
    positivity
  have u := Univariate.data s big
  have wp : 0 < a.w := u.h.wp
  have vp : 0 < a.v := u.h.vp
  have ip : 0 < a.I := zero_lt_one.trans_le u.IJ.1
  have hw : a.test.w = 1/(Length.mass b M * a.I^b.k) := rfl
  rw [hw,g,scale]
  change _ = 1/(a.w*a.v*a.I^b.k)
  field_simp

theorem productScale (s : Setup.Genuine b v)
    (big : Family.threshold (Family.exponent 4083 4079) ≤ M)
    (hi : i ∈ range b.k) :
    let a := Progression.data M s
    a.test.w / ((Setup.F b i).totient:ℝ) = ReverseMain.density a i * scale a := by
  intro a
  have e : (a.test.w / a.v) * width a i id = scale a := primeScale s big hi
  have vp : 0 < a.v := Length.logPower b big
  have dp : 0 < ReverseMain.right a i - ReverseMain.left a i :=
    sub_pos.mpr (ProductReturn.interval b big hi).lr
  rw [← e,width,ReverseMain.density,id,id]
  field_simp
  rfl

theorem above {V : ℝ} (vp : 0 < V) (t : List ℕ)
    (atoms : ∀ b ∈ y, 80 ≤ b ∧ b < 340) (m : t ∈ lists V y) :
    ∀ p ∈ t, p.Prime ∧ directEnd*V ≤ lg p := by
  induction y generalizing t with
  | nil =>
    simp only [lists,mem_singleton] at m
    simp [m]
  | cons j y ih =>
    obtain ⟨⟨p,l⟩,h,rfl⟩ := mem_image.mp m
    obtain ⟨hp,hl⟩ := mem_product.mp h
    intro x hx
    rcases List.mem_cons.mp hx with rfl|mem
    · obtain ⟨pp,b,_⟩ := (memAtom vp).mp hp
      refine ⟨pp,?_⟩
      have k : (80:ℝ) ≤ j := by exact_mod_cast (atoms j (.head _)).1
      have u := (le_div_iff₀ vp).mp (k.trans b)
      unfold lg directEnd
      linarith only [u]
    exact ih _ (fun k h => atoms k (.tail _ h)) hl x mem

def ReservedSmall (a : Main.Data) (v : ℕ) := lg v < directEnd*a.v

theorem plain (a : Main.Data) (vp : 0 < a.v) : ReservedSmall a 1 := by
  simp [ReservedSmall,lg,directEnd,vp]

theorem allowed (big : Family.threshold (Family.exponent 4083 4079) ≤ a.M)
    (sv : ReservedSmall a v) (hr : r ∈ Cells.signedRows) (hy : y ∈ Price.pieces r.bins)
    (ht : t ∈ lists a.v y) (l : q.z ≤ directEnd) :
    Allowed a v q t.toFinset := by
  have vp : 0 < a.v := Length.logPower a.b big
  have b (p) (hp : p ∈ t.toFinset) :=
    above vp t (cellRange hr hy).1 ht p (List.mem_toFinset.mp hp)
  obtain ⟨z,k,_⟩ := Mertens.cutoffs a.b big (z := directEnd) (by norm_num [directEnd])
  refine ⟨?_,fun p hp => ⟨k.trans (b p hp).2,
    (mul_le_mul_of_nonneg_right l vp.le).trans (b p hp).2⟩⟩
  intro p hp
  obtain ⟨pp,h⟩ := b p hp
  refine ⟨pp,?_,fun eq => sv.not_ge (eq ▸ h)⟩
  by_contra! le
  exact z.not_ge (h.trans (log_le_log (Nat.cast_pos.mpr pp.pos) (Nat.cast_le.mpr le)))

#print axioms primeScale
#print axioms productScale
#print axioms above
#print axioms plain
#print axioms allowed
end Gap287.G41.Term
