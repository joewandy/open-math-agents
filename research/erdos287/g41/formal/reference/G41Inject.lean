import G41Retain
import G41SlotBounds

/-! An error subset T is charged by retaining both owners at every
deleted prime. Together with the independent tuple this recovers the
original pair of rows, even at a disagreement between the two rows. -/
noncomputable section
namespace Gap287.G41.Inject
open Finset Real Slots Univariate Pairing Collapse
open scoped Classical
set_option maxHeartbeats 2600000

abbrev Code (k : ℕ) (T : Finset ℕ) := ↥T → Option (Fin k) × Option (Fin k)

def encode {k : ℕ} (T : Finset ℕ) (z : Row k × Row k) : Code k T :=
  fun p => (Rounding.owner z.1 p.val,Rounding.owner z.2 p.val)

def total (a : Main.Data) (E : Finset ℕ) (l r : Option ℕ) (T : Finset ℕ) :=
  if T = ∅ then Slots.base a E l r else Slots.top a E l r

variable {a : Main.Data} {E H T : Finset ℕ} {l r : Option ℕ} {x y : Duo a}

theorem equalRow {k : ℕ} {u v : Row k} {P : Finset ℕ} (ht : T ⊆ P)
    (ru : piece P u = u) (rv : piece P v = v)
    (o : ∀ p ∈ T, Rounding.owner u p = Rounding.owner v p)
    (b : piece (P \ T) u = piece (P \ T) v) : u = v := by
  funext i
  have same : piece T u i = piece T v i := prod_congr rfl
    fun p hp => by simp only [o p hp]
  have s := multiply u ht i
  rw [same,b,multiply v ht i,ru,rv] at s
  exact s.symm

theorem inject (sub : T ⊆ pool a l r) (hx : x ∈ area a l r) (hy : y ∈ area a l r)
    (e : aligned E (pool a l r \ T) x.1 x.2) (f : aligned E (pool a l r \ T) y.1 y.2)
    (u : packet (a := a) E (pool a l r \ T) x = packet (a := a) E (pool a l r \ T) y)
    (v : encode T x = encode T y) : x = y := by
  have c (p : ℕ) (hp : p ∈ T) := congrFun v ⟨p,hp⟩
  obtain ⟨i,j⟩ := Collapse.recover hx
  obtain ⟨m,n⟩ := Collapse.recover hy
  exact Prod.ext (equalRow sub i m (fun p h => congrArg Prod.fst (c p h))
    ((merge e).1.symm.trans ((congrArg left u).trans (merge f).1)))
    (equalRow sub j n (fun p h => congrArg Prod.snd (c p h))
    ((merge e).2.symm.trans ((congrArg (right E) u).trans (merge f).2)))

theorem nonneg (u : Estimates a) (b : Bool) (E : Finset ℕ) (l r : Option ℕ) :
    ∀ i, ∀ m ∈ S a b E l r i, 0 ≤ w a E l r i m := by
  cases b
  · exact (u.support (label E l r)).nn
  · exact (dominant a (label (k := a.b.k) E l r) u.hp).nn

theorem sumWeight (a : Main.Data) (E : Finset ℕ) (l r : Option ℕ) (T : Finset ℕ) :
    (∑ x ∈ box a (decide (T ≠ ∅)) E l r ×ˢ (univ : Finset (Code a.b.k T)),
      Truncation.weight (w a E l r) x.1) =
      (((a.b.k:ℝ)+1)^2)^T.card * total a E l r T := by
  rw [sum_product]
  simp only [sum_const,nsmul_eq_mul,← mul_sum,card_univ,Code,Fintype.card_fun,
    Fintype.card_prod,Fintype.card_option,Fintype.card_fin,Fintype.card_coe,Nat.cast_pow,
    Nat.cast_add,Nat.cast_one,← sq]
  by_cases h : T = ∅
  · simp only [box,h,ne_eq,not_true_eq_false,decide_false,total,if_true,Slots.base,
      ← Truncation.cartesian];rfl
  · rw [total,if_neg h,decide_eq_true h,Slots.top,← Truncation.cartesian];rfl

theorem upper (u : Estimates a) (E : Finset ℕ) (sub : T ⊆ pool a l r) :
    (∑ z ∈ area a l r, term a E (pool a l r \ T) l r z) ≤
      (((a.b.k:ℝ)+1)^2)^T.card * total a E l r T := by
  let P := pool a l r \ T
  let active := (area a l r).filter fun z => aligned E P z.1 z.2
  let f (x : Duo a) := (packet (a := a) E P x,encode T x)
  have hi : Set.InjOn f (↑active : Set (Duo a)) := by
    intro x hx y hy e
    exact inject sub (mem_filter.mp hx).1 (mem_filter.mp hy).1
      (mem_filter.mp hx).2 (mem_filter.mp hy).2 (congrArg Prod.fst e) (congrArg Prod.snd e)
  have hs : active.image f ⊆ box a (decide (T ≠ ∅)) E l r ×ˢ (univ : Finset (Code a.b.k T)) := by
    intro z h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact mem_product.mpr ⟨intoBox (mem_filter.mp hx).1 (mem_filter.mp hx).2,mem_univ _⟩
  rw [← sumWeight]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun z h _ =>
    Truncation.nonneg (nonneg u _ E l r) (mem_product.mp h).1))
  rw [sum_image hi]
  have s : (∑ z ∈ active, term a E P l r z) = ∑ z ∈ area a l r, term a E P l r z := by
    apply sum_subset (filter_subset _ _)
    intro x hx hn
    have bad : ¬aligned E P x.1 x.2 := fun w => hn (mem_filter.mpr ⟨hx,w⟩)
    simp [term,unaligned bad]
  rw [← s]
  exact sum_le_sum (fun z h => (charge u (mem_filter.mp h).1 sdiff_subset (mem_filter.mp h).2).2)

#print axioms equalRow
#print axioms inject
#print axioms nonneg
#print axioms sumWeight
#print axioms upper
end Gap287.G41.Inject
