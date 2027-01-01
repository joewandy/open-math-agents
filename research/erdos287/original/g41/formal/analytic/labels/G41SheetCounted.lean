import G41SheetExchange

noncomputable section G41DetectCounted

/-! The expanded label sum is exactly the sum over all independent
coordinates with the joint squarefree test. No multiplicity is lost
by retaining the auxiliary assignment inside a shared row. -/
namespace Gap287.G41.Roster.Data
open Finset Double
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {U V W L H : Type} {z : Data U V W L H}
    {i : Row U} {j : Col V W L H} {u : U}

def eligible (z : Data U V W L H) (u : U) (j : Col V W L H) :=
  Squarefree (z.main u j*z.auxMod j.2.2.2)

def group (z : Data U V W L H) (u : U) (j : Col V W L H) : Row U :=
  (u,z.sig j.2.2.2)

theorem ok (hj : j ∈ z.inside i) : z.eligible i.1 j := by
  unfold eligible
  rw [← product hj]
  exact sq hj

theorem place (hu : u ∈ z.s.set) (hj : j ∈ z.entries) (h : z.eligible u j) :
    z.group u j ∈ z.outside ∧ j ∈ z.inside (z.group u j) := by
  have t : j ∈ z.inside (z.group u j) := by
    refine mem_filter.mpr ⟨hj,rfl,?_⟩
    unfold eligible main auxMod at h
    unfold common rest group sig
    dsimp
    convert h using 1
    ring
  have a : j.2.2.2 ∈ z.aux :=
    (mem_product.mp (mem_product.mp (mem_product.mp hj).2).2).2
  exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hu,mem_image_of_mem _ a⟩,j,t⟩,t⟩

theorem group_eq (hj : j ∈ z.inside i) : z.group i.1 j = i := by
  rw [group,atRow hj]

theorem tally (z : Data U V W L H) (f : Row U → Col V W L H → ℂ) :
    (∑ i ∈ z.outside, ∑ j ∈ z.inside i, f i j) =
      ∑ u ∈ z.s.set, ∑ j ∈ z.entries, if z.eligible u j then f (z.group u j) j else 0 := by
  rw [sum_sigma',← sum_product',← sum_filter]
  refine sum_bij (fun v _ => (v.1.1,v.2)) ?_ ?_ ?_ ?_
  · intro v hv
    obtain ⟨a,b⟩ := mem_sigma.mp hv
    exact mem_filter.mpr ⟨mem_product.mpr ⟨row a,(mem_filter.mp b).1⟩,ok b⟩
  · rintro ⟨i,j⟩ h ⟨k,l⟩ g e
    have a := group_eq (mem_sigma.mp h).2
    have b := group_eq (mem_sigma.mp g).2
    dsimp only at a b e
    obtain ⟨x,y⟩ := Prod.mk.inj e
    have d : i = k := a.symm.trans (by rw [x,y,b])
    rw [d,y]
  · rintro ⟨u,j⟩ h
    obtain ⟨a,b⟩ := mem_filter.mp h
    obtain ⟨c,d⟩ := mem_product.mp a
    exact ⟨⟨z.group u j,j⟩,mem_sigma.mpr (place c d b),rfl⟩
  intro v h
  dsimp only
  rw [group_eq (mem_sigma.mp h).2]

theorem labelled (e : z.Sound) (n : ℕ) (g : U → Col V W L H → ℂ)
    (eq : ∀ i ∈ z.outside, ∀ j ∈ z.inside i,
      (unitTest ((z.family e).atom i j) n : ℂ) = g i.1 j) :
    (z.family e).labelled z.outerWeight n =
      ∑ u ∈ z.s.set, ∑ j ∈ z.entries, if z.eligible u j then
        z.s.wt u * z.innerWeight j * g u j else 0 := by
  have h := z.tally (fun i j => z.s.wt i.1 * z.innerWeight j * g i.1 j)
  change _ = ∑ u ∈ z.s.set, ∑ j ∈ z.entries, if z.eligible u j then
    z.s.wt (z.group u j).1 * z.innerWeight j * g (z.group u j).1 j else 0
  rw [← h,Double.Family.labelled]
  refine sum_congr rfl fun i hi => ?_
  rw [Double.Family.kernel,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [eq i hi j hj,mul_assoc]
  rfl

end Gap287.G41.Roster.Data
end G41DetectCounted
