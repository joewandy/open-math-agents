import G41ClassicalSpan
import G41ClassicalClosure
import G41HBBlendBatch
import G41HBBlendPool
import G41SheetExpansion

noncomputable section G41DetectCodec

/-! The original words are converted to finite coordinate labels only
after fixing the two word lengths. The short word remains recoverable
because its primes are ordered and distinct. -/
namespace Gap287.G41.Slot.Grouping
open Finset Real Rosser HB Deal
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

abbrev Raw := Blend.Raw
abbrev PartSize := Roots.Assignment → ℕ

structure Input (m : ℕ) where
  a : Main.Data
  v : ℕ
  i : ℕ
  j : ℕ
  F : Finset Roots.Assignment
  J : Finset (List ℕ)
  x : ℝ
  b : ℝ
  z : ℝ
  early : Bool
  up : Bool
  adapt : Bool
  neg : Bool

variable {m l : ℕ} (f : Input m) (q d : PartSize) (w : Raw)

def atIndex (t : List ℕ) (i : Fin m) := t[i.val]?.getD 1

theorem at_length {t : List ℕ} (h : t.length = m) :
    List.ofFn (atIndex (m:=m) t) = t := by
  subst m
  have e : atIndex (m:=t.length) t = t.get := by
    funext i
    simp [atIndex,i.isLt]
  rw [e,List.ofFn_get]

def coord (m l : ℕ) (q d : PartSize) (w : Raw) : Coord m l :=
  make (q w.1) (d w.1) w.2.1.prod (atIndex w.2.2.1) (atIndex w.2.2.2)

def encodeAt (m l : ℕ) (q d : PartSize) (w : Raw) : Record m l :=
  (w.1,coord m l q d w)

theorem coord_marks (l : ℕ) (h : w.2.2.1.length = m) :
    primes (coord m l q d w) = w.2.2.1 := by rw [coord,make_primes,at_length h]

theorem coord_late (m : ℕ) (h : w.2.2.2.length = l) :
    late (coord m l q d w) = w.2.2.2 := by rw [coord,make_late,at_length h]

def shortWords := rules (Partner.S f.a f.v) f.early (shortLevel f.a.v)

def decode (n : ℕ) :=
  if h : ∃ t ∈ shortWords f, t.prod = n then h.choose else []

theorem decoded {s : List ℕ} (e : s ∈ shortWords f) : decode f s.prod = s := by
  have pr : Rosser.Primes (Partner.S f.a f.v) := fun _ h => (blockSpec.mp h).1
  have h : ∃ t ∈ shortWords f, t.prod = s.prod := ⟨s,e,rfl⟩
  rw [decode,dite_eq_left h]
  exact Word.modulusInjective pr _ _ h.choose_spec.1 e h.choose_spec.2

def back (t : Record m l) : Raw :=
  (t.1,decode f (t.2 .short),primes t.2,late t.2)

theorem inverse (hs : w.2.1 ∈ shortWords f)
    (hm : w.2.2.1.length = m) (hl : w.2.2.2.length = l) :
    back f (encodeAt m l q d w) = w := by
  change (w.1,decode f w.2.1.prod,primes (coord m l q d w),late (coord m l q d w)) = w
  rw [decoded f hs,coord_marks _ _ _ _ hm,coord_late _ _ _ _ hl]

theorem marks_size (p : Coord m l) : (primes p).length = m := by
  rw [primes,List.length_map,marks_length]

theorem late_size (p : Coord m l) : (late p).length = l := by
  rw [late,List.length_map,longs_length]

theorem rebuild (t : Record m l) (a : t.2 .shared = q t.1) (b : t.2 .extra = d t.1)
    (c : t.2 .short = (decode f (t.2 .short)).prod) :
    encodeAt m l q d (back f t) = t := by
  exact Prod.ext rfl (Slot.unique a.symm b.symm c.symm
    (coord_marks q d (back f t) l (marks_size t.2))
    (coord_late q d (back f t) m (late_size t.2)))

def Input.pool := Blend.pool f.a f.v f.i f.F f.J f.x f.b f.z f.early f.up f.adapt f.neg
def Input.request (p : Coord m l) :=
  Slot.request f.a.v f.b f.z f.early f.up f.adapt p

def Input.accepts (E : Roots.Assignment) (s : List ℕ) (p : Coord m l) :=
  accepted f.a f.v f.i E s f.x f.b f.z f.early f.up f.adapt f.neg p

def Input.tests (l : ℕ) :=
  gate m l (Setup.F f.a.b f.i) f.x f.a.v f.b f.up f.neg

theorem branch_level (p : Coord m l) :
    level f.a.v f.b p = f.b-(Draws.logs f.a.v (primes p)).sum := by
  rw [logs_sum]
  rfl

theorem membership (p : Coord m l) (E : Roots.Assignment) (s : List ℕ) :
    (E,s,primes p,late p) ∈ f.pool ↔ E ∈ f.F ∧ primes p ∈ f.J ∧ f.accepts E s p := by
  rw [Input.pool,Blend.mem_pool,Input.accepts,accepted,Slot.request,branch_level f]

end Gap287.G41.Slot.Grouping
end G41DetectCodec
