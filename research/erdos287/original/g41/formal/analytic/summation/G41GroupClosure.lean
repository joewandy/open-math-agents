import G41GroupBatch

noncomputable section G41DetectPartition

/-! Grouping by coordinate intervals preserves a useful closure
property. Whenever an original term can be reconstructed from its
projected coordinates, the term remains in every previously chosen
group. This works for a second grouping after the auxiliary split. -/
namespace Gap287.G41.Slot.Grouping
open Finset Real Rosser HB Deal
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3100000

variable {m l n h : ℕ} {f : Input m} {w : Raw} {T : Finset Raw}
    {q d : PartSize} {p : Coord m l} {E : Roots.Assignment} {s : List ℕ}

structure Group (f : Input m) (n h l : ℕ) (T : Finset Raw) : Prop where
  sub : T ⊆ f.terms n h l
  close : ∀ w ∈ f.terms n h l,
    (∀ (q d : PartSize) (i : Pos m l), ∃ t ∈ T, coord m l q d w i = coord m l q d t i) →
    w ∈ T

def code (m l : ℕ) (q d : PartSize) (w : Raw) (i : Pos m l) := bin (coord m l q d w i)
def pieceAt (T : Finset Raw) (q d : PartSize) (p : Coord m l) :=
  T.filter fun w => code m l q d w = p
def labels (m l : ℕ) (T : Finset Raw) (q d : PartSize) := T.image (encodeAt m l q d)

theorem initial (f : Input m) (n h l : ℕ) : Group f n h l (f.terms n h l) :=
  ⟨Subset.rfl,fun _ g _ => g⟩

theorem Group.next (r : Group f n h l T) (q d : PartSize) (p : Coord m l) :
    Group f n h l (pieceAt T q d p) := by
  refine ⟨fun w g => r.sub (mem_filter.mp g).1,?_⟩
  intro w g e
  refine mem_filter.mpr ⟨r.close w g ?_,?_⟩
  · intro a b i
    obtain ⟨t,ht,k⟩ := e a b i
    exact ⟨t,(mem_filter.mp ht).1,k⟩
  funext i
  obtain ⟨t,ht,k⟩ := e q d i
  exact (congrArg bin k).trans (congrFun (mem_filter.mp ht).2 i)

theorem mem_labels {t : Record m l} :
    t ∈ labels m l T q d ↔ ∃ w ∈ T, encodeAt m l q d w = t := by
  simp only [labels,mem_image]

theorem member (m l : ℕ) (q d : PartSize) (hw : w ∈ T) :
    encodeAt m l q d w ∈ labels m l T q d := mem_labels.mpr ⟨_,hw,rfl⟩

theorem alignment (m l : ℕ) (T : Finset Raw) (q d : PartSize) :
    Aligned (labels m l T q d) q d := by
  intro t ht
  obtain ⟨w,_,rfl⟩ := mem_labels.mp ht
  exact ⟨rfl,rfl⟩

theorem raw_full (m l : ℕ) (q d : PartSize) (e : T.Nonempty) :
    (labels m l T q d).Nonempty := by
  obtain ⟨w,hw⟩ := e
  exact ⟨_,member m l q d hw⟩

def word (f : Input m) (t : Record m l) := decode f (t.2 .short)

variable (a : Legal f) (r : Group f n h l T) (s₀ : Split f q d)
    {t : Record m l}

include a r in
theorem observed (ht : t ∈ labels m l T q d) :
    back f t ∈ T ∧ encodeAt m l q d (back f t) = t := by
  obtain ⟨w,hw,rfl⟩ := mem_labels.mp ht
  rw [recover a q d (r.sub hw)]
  exact ⟨hw,rfl⟩

include a r in
theorem facts (ht : t ∈ labels m l T q d) :
    t.1 ∈ f.F ∧ primes t.2 ∈ f.J ∧ f.accepts t.1 (word f t) t.2 ∧
    t.2 .short = (word f t).prod ∧ t.1.card = n ∧ (word f t).length = h := by
  have e := observed a r ht
  have w := data (r.sub e.1)
  obtain ⟨u,v,g⟩ := (membership f t.2 t.1 (word f t)).mp w.1
  exact ⟨u,v,g,(congrArg (fun s => s.2 .short) e.2).symm,w.2.1,w.2.2.1⟩

include a r in
theorem short (ht : t ∈ labels m l T q d) : word f t ∈ shortWords f :=
  (prior (data (r.sub (observed a r ht).1)).1).2.2

include a r s₀ in
theorem details (ht : t ∈ labels m l T q d) :
    (∀ i, 1 ≤ t.2 i ∧ (t.2 i:ℝ) ≤ f.x) ∧
    Holds (f.tests l) t.2 ∧ cheap f.x (Setup.F f.a.b f.i) n h m l := by
  obtain ⟨w,hw,rfl⟩ := mem_labels.mp ht
  exact original a s₀ (r.sub hw)

include a r s₀ in
theorem auxiliary_eq (ht : t ∈ labels m l T q d) : auxiliary t.2 = Smooth.auxMod t.1 := by
  have e := alignment m l T q d t ht
  rw [auxiliary,e.1,e.2,s₀ _ (facts a r ht).1]

include a r s₀ in
theorem usable (ht : t ∈ labels m l T q d) :
    Cut.Kept f.a f.v f.i f.j f.x t (word f t) := by
  obtain ⟨hf,hj,k,g,_⟩ := facts a r ht
  exact Cut.kept a.genuine a.hi (a.valid _ hf) (a.allow _ hj) (auxiliary_eq a r s₀ ht) g k

end Gap287.G41.Slot.Grouping
end G41DetectPartition
