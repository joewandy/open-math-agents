import G41SheetRanksMaps

/-! All six multiplicities use restrictions of the same full product.
The column tuple, each leading choice and each complementary tuple are
counted as labels, even when positional products coincide. -/
noncomputable section
namespace Gap287.G41.Slot.Deal
open Finset Double Real Setup
open scoped Classical
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

variable {m l k : ℕ} {V : ℝ}

open Roster

namespace BlockRank
namespace Facts
variable {a : Main.Data} {r i j : ℕ} {z : Table m l} {b : Roots.Assignment → ℕ}
    (g : Facts z a r i j b V)
    {u : RowAt m l} {t : Section m l} {E F : Roots.Assignment}
include g

theorem inn (hu : u ∈ z.outside) : Multiplicity (z.inside u) z.rest (LabelCount.m V) := by
  refine g.residual u.2 (fun t => (t.1,t.2.1,t.2.2.1)) (fun t => t.2.2.2)
    (fun _ ht => g.rightLimit hu ht) ?_ ?_ ?_
  · intro t ht
    obtain ⟨x,y,l,_⟩ := Roster.Data.slots ht
    exact ⟨fun w => dvd_mul_of_dvd_left (g.right _ x w) _,
      fun w => dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (g.once _ y w) _) _,
      fun w => dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
        (dvd_mul_of_dvd_left (g.last _ l w) _) _) _⟩
  · intro t ht
    exact ⟨(Roster.Data.slots ht).2.2.2,Roster.Data.atRow ht,
      dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) _⟩
  rintro ⟨x,y,l,E⟩ ⟨x',y',l',E'⟩ eq roots
  simp only [Prod.mk.injEq] at eq ⊢
  exact ⟨eq.1,eq.2.1,eq.2.2,roots⟩

theorem lead₁ :
    Multiplicity (z.seen.image Roster.Data.pair) z.first (LabelCount.m V) := by
  refine plain g.height g.marks g.words (fun x => (x.1,x.2,neutral)) ?_ ?_ ?_
  · intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    obtain ⟨u,hu,ht⟩ := mem_biUnion.mp ht
    exact (g.rightLimit hu ht).ofDvd (by rw [z.split₁ t]; exact dvd_mul_right _ _)
  · intro x hx
    obtain ⟨ha,hb,_⟩ := Roster.Data.lead₁ hx
    exact ⟨fun w => dvd_mul_of_dvd_left (g.right _ ha w) _,
      fun w => dvd_mul_of_dvd_right (g.once _ hb w) _,fun _ => one_dvd _⟩
  intro x y eq
  simp only [Prod.mk.injEq] at eq
  exact Prod.ext eq.1 eq.2.1

theorem lead₂ :
    Multiplicity (z.seen.image Prod.fst) z.a.size (LabelCount.m V) := by
  refine plain g.height g.marks g.words (fun x => (x,neutral,neutral)) ?_ ?_ ?_
  · intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    obtain ⟨u,hu,ht⟩ := mem_biUnion.mp ht
    exact (g.rightLimit hu ht).ofDvd (by rw [z.split₂ t]; exact dvd_mul_right _ _)
  · intro x hx
    exact ⟨g.right _ (Roster.Data.lead₂ hx).1,fun _ => one_dvd _,fun _ => one_dvd _⟩
  exact fun _ _ eq => congrArg Prod.fst eq

theorem remain₁ (hu : u ∈ z.outside) :
    Multiplicity ((z.inside u).image (fun t => t.2.2)) z.firstRest (LabelCount.m V) := by
  refine g.residual u.2 (fun x => (x.1,neutral,neutral)) Prod.snd ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    exact (g.rightLimit hu ht).ofDvd (by rw [z.split₁ t]; exact dvd_mul_left _ _)
  · intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    exact ⟨fun w => dvd_mul_of_dvd_left (g.last _ (Roster.Data.slots ht).2.2.1 w) _,
      fun _ => one_dvd _,fun _ => one_dvd _⟩
  · intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    exact ⟨(Roster.Data.slots ht).2.2.2,Roster.Data.atRow ht,dvd_mul_left _ _⟩
  exact fun _ _ eq roots => Prod.ext (congrArg (fun t : Triple m l => t.1) eq) roots

theorem remain₂ (hu : u ∈ z.outside) :
    Multiplicity ((z.inside u).image Prod.snd) z.secondRest (LabelCount.m V) := by
  refine g.residual u.2 (fun x => (x.1,x.2.1,neutral)) (fun x => x.2.2) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    exact (g.rightLimit hu ht).ofDvd (by rw [z.split₂ t]; exact dvd_mul_left _ _)
  · intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    obtain ⟨_,hb,hc,_⟩ := Roster.Data.slots ht
    exact ⟨fun w => dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (g.once _ hb w) _) _,
      fun w => dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (g.last _ hc w) _) _,
      fun _ => one_dvd _⟩
  · intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    exact ⟨(Roster.Data.slots ht).2.2.2,Roster.Data.atRow ht,dvd_mul_left _ _⟩
  intro x y eq roots
  simp only [Prod.mk.injEq] at eq
  exact Prod.ext eq.1 (Prod.ext eq.2.1 roots)

theorem all : z.Counts (LabelCount.m V) :=
  ⟨g.out,fun _ hu => g.inn hu,g.lead₁,g.lead₂,
    fun _ hu => g.remain₁ hu,fun _ hu => g.remain₂ hu⟩

#print axioms inn
#print axioms lead₁
#print axioms lead₂
#print axioms remain₁
#print axioms remain₂
#print axioms all
end Facts
end BlockRank
end Gap287.G41.Slot.Deal
end
