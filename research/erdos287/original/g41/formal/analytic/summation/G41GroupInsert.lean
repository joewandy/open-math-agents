import G41GroupClosure

noncomputable section G41DetectRejoin

/-! If the tests succeed on a crossed tuple, it belongs to the input
group. The auxiliary checks are imposed on the full assignment. The
short word is taken from a coordinate with that very product. -/
namespace Gap287.G41.Slot.Grouping
open Finset Real Rosser HB Deal
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

variable {m l n h : ℕ} {f : Input m} {w : Raw} {T : Finset Raw}
    {q d : PartSize} {p : Coord m l} {E : Roots.Assignment} {s : List ℕ}
    (a : Legal f) (r : Group f n h l T) (s₀ : Split f q d)
local notation "A" => labels m l T q d

theorem alter {k : Pos m l} (q d e b : PartSize) (w : Raw)
    (hs : k ≠ .shared) (hd : k ≠ .extra) : coord m l e b w k = coord m l q d w k := by
  cases k <;> first | rfl | contradiction

def Cross (S : Finset (Record m l)) (p : Coord m l) :=
  ∀ k, ∃ t ∈ S, p k = t.2 k

include r in
theorem rejoin (he : E ∈ (A).image Prod.fst)
    (x : Cross A p) (hw : w ∈ f.terms n h l) (e : encodeAt m l q d w = (E,p)) :
    (E,p) ∈ A := by
  obtain ⟨t,ht,k⟩ := mem_image.mp he
  obtain ⟨z,hz,rfl⟩ := mem_labels.mp ht
  have ze : z.1 = E := k
  have we : w.1 = E := congrArg Prod.fst e
  refine mem_labels.mpr ⟨w,r.close w hw ?_,e⟩
  intro c b i
  by_cases hs : i = .shared
  · refine ⟨z,hz,?_⟩
    subst i
    exact congrArg c (we.trans ze.symm)
  by_cases hd : i = .extra
  · refine ⟨z,hz,?_⟩
    subst i
    exact congrArg b (we.trans ze.symm)
  obtain ⟨t,ht,j⟩ := x i
  obtain ⟨u,hu,rfl⟩ := mem_labels.mp ht
  refine ⟨u,hu,?_⟩
  rw [alter q d c b w hs hd,alter q d c b u hs hd]
  exact (congrFun (congrArg Prod.snd e) i).trans j

include a r in
theorem short_data (x : Cross A p) :
    decode f (p .short) ∈ shortWords f ∧ p .short = (decode f (p .short)).prod ∧
    (decode f (p .short)).length = h := by
  obtain ⟨t,ht,e⟩ := x .short
  rw [e]
  have b := (facts a r ht).2.2.2
  exact ⟨short a r ht,b.1,b.2.2⟩

include a r in
theorem long_data (x : Cross A p) : ∀ i, p (.long i) ∈ Partner.L f.a f.v f.z := by
  intro i
  obtain ⟨t,ht,e⟩ := x (.long i)
  rw [e]
  exact long_support a.vp (facts a r ht).2.2.1.2.2.1 i

include a r s₀ in
theorem insert (he : E ∈ (A).image Prod.fst)
    (fp : p .shared = q E) (bp : p .extra = d E) (x : Cross A p)
    (g : Holds (f.tests l) p) (cop : (Smooth.auxMod E).Coprime (coreSize p)) :
    (E,p) ∈ A := by
  obtain ⟨t,ht,k⟩ := mem_image.mp he
  obtain ⟨hf,_,_,_,size,_⟩ := facts a r ht
  have eF : E ∈ f.F := k ▸ hf
  have eJ := a.combine A p (fun _ h => (facts a r h).2.1) x
  have eq : p .shared*p .extra = Smooth.auxMod E := by rw [fp,bp,s₀ _ eF]
  obtain ⟨hs,sp,sl⟩ := short_data a r x
  have mem : f.accepts E (decode f (p .short)) p := by
    have pos (i) : 0 < p i := by
      obtain ⟨u,hu,k⟩ := x i
      rw [k]
      exact ((details a r s₀ hu).1 _).1
    have c := cop.of_dvd_right (core_mem (p:=p) (i:=.short) (.inl rfl))
    rw [sp] at c
    apply (selection a.genuine a.hi (a.valid _ eF) a.vp pos (a.allow _ eJ)
      a.up eq sp hs c (long_data a r x)).mpr
    refine ⟨g,?_⟩
    rw [sl,← k,size]
    exact (details a r s₀ ht).2.2
  have h₁ := (membership f p E _).mpr ⟨eF,eJ,mem⟩
  have h₂ : back f (E,p) ∈ f.terms n h l :=
    Blend.mem_batch.mpr ⟨h₁,k ▸ size,sl,late_size p⟩
  exact rejoin r he x h₂ (rebuild f q d (E,p) fp bp sp)

include a r s₀ in
theorem closed (sf : ∀ t ∈ A, Squarefree (whole t.2))
    (he : E ∈ (A).image Prod.fst) (fp : p .shared = q E) (bp : p .extra = d E)
    (x : Cross A p) :
    (E,p) ∈ A ↔ Holds (f.tests l) p ∧ (Smooth.auxMod E).Coprime (coreSize p) := by
  refine ⟨fun k => ⟨(details a r s₀ k).2.1,?_⟩,fun k => insert a r s₀ he fp bp x k.1 k.2⟩
  have h : Squarefree (whole p) := sf _ k
  have e : auxiliary p = Smooth.auxMod E := auxiliary_eq a r s₀ k
  rw [whole_partner,e] at h
  exact Nat.coprime_of_squarefree_mul h

end Gap287.G41.Slot.Grouping
end G41DetectRejoin
