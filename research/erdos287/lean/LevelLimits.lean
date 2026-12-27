import LevelApplication

/-! A failed extension consumes distinct selected and omitted sites.
Its quantitative obstruction gives a sufficient size test in either direction. -/

noncomputable section
namespace Gap287.G23.LevelClear
open Finset Five Real
open scoped Classical

variable {N D p e : ℕ} {u : ℝ} {Z : ℕ → Prop} {W : Finset Couple}

def omissions (N : ℕ) (u : ℝ) (Z : ℕ → Prop) :=
  (interval N u).filter Z

theorem selected_count (h : Actual N p e u)
    (pairs : ∀ w ∈ W, h.level.Pair (active N D) Z w)
    (apart : (W:Set Couple).PairwiseDisjoint Couple.ends) :
    #W ≤ #(fixed N D u Z) := by
  have get : ∀ w ∈ W, ∃ n ∈ w.ends, n ∈ fixed N D u Z := by
    intro w hw
    have good := pairs w hw
    rcases good.selected with yes | yes
    · have sh : short N D u w.n := good.both.1
      exact ⟨w.n,by simp [Couple.ends],mem_filter.mpr ⟨mem_Icc.mpr ⟨sh.1,sh.2.1⟩,sh,yes⟩⟩
    · have sh : short N D u (w.n+1) := good.both.2
      exact ⟨w.n+1,by simp [Couple.ends],mem_filter.mpr ⟨mem_Icc.mpr ⟨sh.1,sh.2.1⟩,sh,yes⟩⟩
  choose! f site member using get
  apply card_le_card_of_injOn f (fun {i} hi => member i hi)
  intro w hw v hv eq
  exact by_contra fun ne =>
    disjoint_left.mp (apart hw hv ne) (site w hw) (eq.symm ▸ site v hv)

theorem omitted_count (b : Basis N D u) (data : Prescription N D u Z) (h : Actual N p e u)
    (pairs : ∀ w ∈ W, h.level.Pair (active N D) Z w)
    (apart : (W:Set Couple).PairwiseDisjoint Couple.bases) :
    2 * #W ≤ #(omissions N u Z) := by
  let P := W.biUnion Couple.bases
  have size : #P = 2 * #W := by
    have two : ∀ w ∈ W, #w.bases = 2 := by
      intro w hw
      simp [Couple.bases,(pairs w hw).different]
    rw [show #P = _ from card_biUnion apart,sum_congr rfl two,sum_const,nsmul_eq_mul,mul_comm]
    simp
  have get : ∀ q ∈ P, ∃ n ∈ omissions N u Z, ∃ j,
      h.level.Short (active N D) q j ∧ q^(j+1) ∣ n := by
    intro q hq
    obtain ⟨w,hw,hqw⟩ := mem_biUnion.mp hq
    obtain ⟨_,_,_,j,⟨hit,_,hz,dv⟩,_⟩ := (pairs w hw).by_base hqw
    have top := data.omitted _ hz
    exact ⟨_,mem_filter.mpr ⟨mem_Icc.mpr ⟨top.1,top.2.1⟩,hz⟩,j,hit,dv⟩
  choose! f member witness using get
  rw [← size]
  apply card_le_card_of_injOn f (fun {i} hi => member i hi)
  intro q hq r hr eq
  obtain ⟨i,qi,di⟩ := witness q hq
  obtain ⟨j,rj,dj⟩ := witness r hr
  obtain ⟨low,high⟩ := mem_Icc.mp (mem_filter.mp (member q hq)).1
  exact qi.common rj (b.lo_pos.trans_le low) high di (eq.symm ▸ dj)

theorem Obstruction.cost (b : Basis N D u) (data : Prescription N D u Z)
    (blocked : Obstruction N D u Z) :
    bound N u (cutoff (log N) u) < (#(fixed N D u Z):ℝ) ∧
    2*bound N u (cutoff (log N) u) < (#(omissions N u Z):ℝ) := by
  obtain ⟨p,e,h,_,_,W,big,pairs,bases,ends⟩ := blocked
  have nonneg : 0 ≤ 10^122 * ell (log N) * u^10 * (Five.b (log N))^4 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) b.scale.ep.le)
      (by positivity)) (by positivity)
  have lower : bound N u (cutoff (log N) u) < #W :=
    (div_le_div_of_nonneg_right h.active nonneg).trans_lt big
  refine ⟨lower.trans_le (Nat.cast_le.mpr (selected_count h pairs ends)),?_⟩
  refine (mul_lt_mul_of_pos_left lower (by norm_num : (0:ℝ) < 2)).trans_le ?_
  exact_mod_cast omitted_count b data h pairs bases

theorem extend_sparse (b : Basis N D u) (data : Prescription N D u Z)
    (low : (#(fixed N D u Z):ℝ) ≤ bound N u (cutoff (log N) u) ∨
      (#(omissions N u Z):ℝ) ≤ 2*bound N u (cutoff (log N) u)) :
    ∃ S, Extension N D u Z S := by
  by_contra fail
  obtain ⟨a,b'⟩ := (obstruction b data fail).cost b data
  exact low.elim (not_le.mpr a) (not_le.mpr b')

end Gap287.G23.LevelClear
end
