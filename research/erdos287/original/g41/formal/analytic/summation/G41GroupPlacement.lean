import G41GroupEstimates

noncomputable section G41DetectPlacement

/-! Choose a placement once on the first group. Any later grouping
of the two auxiliary coordinates preserves the placement on the
remaining coordinates. The two new nominal sizes now obey the
auxiliary bounds used in the signed estimate. -/
namespace Gap287.G41.Slot.Grouping
open Finset Real Rosser HB Deal
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {m l n h : ℕ} {f : Input m} {w : Raw} {T : Finset Raw}
    {q d : PartSize} {p p' : Coord m l} {ν ρ : ℝ}
    {D : Deal m l} {C : Cut m l} {c : Roots.Assignment → ℝ}
    (a : Legal f) (r : Group f n h l T)

def Leading (f : Input m) (ρ : ℝ) (E : Roots.Assignment) :=
  front (Smooth.auxMod E) (cap (log f.x) ρ)
def Trailing (f : Input m) (ρ : ℝ) (E : Roots.Assignment) :=
  Slot.back (Smooth.auxMod E) (cap (log f.x) ρ)

theorem moved (h : w ∈ pieceAt (pieceAt T Smooth.auxMod one p) q d p') :
    Same (base p) (base p') := by
  rw [← equal_code (mem_filter.mp h).1,← equal_code h]
  apply Same.nominals
  intro i hi
  obtain ⟨hs,he,_⟩ := (slots_mem i).mp hi
  rw [alter q d Smooth.auxMod one w hs he]

theorem margin (place : D.Placed (log f.x) ν ρ p) : 0 ≤ ρ ∧ ρ ≤ 0.02499 := by
  obtain ⟨_,_,_,_,_,_,fit,_⟩ := place
  exact ⟨fit.lower,fit.upper⟩

include a in
theorem divide (place : D.Placed (log f.x) ν ρ p) : Split f (Leading f ρ) (Trailing f ρ) :=
  fun _ he => (of_root (a.valid _ he) a.scale.lo).factor
    (cap_one (zero_lt_one.trans_le a.scale.last.vp) (margin place).2)

include a r in
theorem shifted (hl : l ≤ 10^12) (place : D.Placed (log f.x) ν ρ p)
    (e : (pieceAt T (Leading f ρ) (Trailing f ρ) p').Nonempty) :
    Shifted (log f.x) ρ (base p') := by
  obtain ⟨w,hw⟩ := e
  have b := divide a place
  have u := member m l (Leading f ρ) (Trailing f ρ) hw
  have band := within a r b p' _ u
  have v := r.next (Leading f ρ) (Trailing f ρ) p'
  obtain ⟨hf,_,k,prod,_⟩ := facts a v u
  have ok := a.valid _ hf
  have short₀ := (mem_filter.mp (mem_product.mp k.2.2.1).1).1
  have sc := actual_scope (Cut.room_data a.scale.last) a.scale.fp a.scale.fixedLog
    a.marked hl a.vp a.scale.lo ok (auxiliary_eq a v b u) prod short₀ band (details a v b u).2.1
  exact sc.shift band (of_root ok a.scale.lo) (margin place).1 (margin place).2 rfl rfl

def Splittable (f : Input m) (l : ℕ) :=
  ∀ (E : Roots.Assignment) (s : List ℕ) (p : Coord m l),
    primes p ∈ f.J → f.accepts E s p →
      Budget f.a.v f.b p ∧ Cells.Split (costs f.a.v p) 0.185 0.405

def Assignable (f : Input m) (l : ℕ) (ν : ℝ) :=
  ∀ (E : Roots.Assignment) (s : List ℕ) (p : Coord m l),
    primes p ∈ f.J → f.accepts E s p →
      Budget f.a.v f.b p ∧ Fits f.a.v f.b ν p

include a r in
theorem smoothPlace (h : Splittable f l) (e : (pieceAt T Smooth.auxMod one p).Nonempty) :
    ∃ C : Cut m l, C.Placed (log f.x) (base p) := by
  obtain ⟨w,hw⟩ := e
  have u := member m l Smooth.auxMod one hw
  have band := within a r (simple f) p _ u
  obtain ⟨_,t,g,_⟩ := facts a (r.next _ _ p) u
  obtain ⟨z,s⟩ := h _ _ _ t g
  exact z.divide a.scale.lo (fun i _ => band i) s

include a r in
theorem signedPlace (h : Assignable f l ν) (e : (pieceAt T Smooth.auxMod one p).Nonempty) :
    ∃ (ρ : ℝ) (D : Deal m l), D.Placed (log f.x) ν ρ (base p) := by
  obtain ⟨w,hw⟩ := e
  have u := member m l Smooth.auxMod one hw
  have band := within a r (simple f) p _ u
  obtain ⟨_,t,g,_⟩ := facts a (r.next _ _ p) u
  obtain ⟨z,s⟩ := h _ _ _ t g
  exact z.allocate a.scale.lo (fun i _ => band i) s

end Gap287.G41.Slot.Grouping
end G41DetectPlacement
