import FiveErase

/-! Pair construction and the links from each end to an actual omitted site. -/

noncomputable section
namespace Gap287.G23.Five
open Finset FiveCenters
open scoped Classical

structure Couple where
  t : ℕ
  n : ℕ
  left : ℕ
  right : ℕ
  deriving Inhabited

def Couple.bases (w : Couple) : Finset ℕ := {w.left,w.right}
def Couple.ends (w : Couple) : Finset ℕ := {w.n,w.n+1}

namespace Level

variable (g : Level) (Q : ℕ → ℕ → Prop) (Z : ℕ → Prop)

/-- The very same power divides n and an omitted neighbor of d i t. -/
def Link (t n q : ℕ) := ∃ i, Index i ∧ ∃ e, g.Hit Q Z t i q e ∧ q^(e+1) ∣ n

structure Pair (w : Couple) : Prop where
  window : g.Window w.t
  lost : g.Lost Z w.t
  range : 2*(g.d*w.t) ≤ w.n ∧ w.n+1 ≤ 6*(g.d*w.t)+3
  left : g.Link Q Z w.t w.n w.left
  right : g.Link Q Z w.t (w.n+1) w.right
  different : w.left ≠ w.right
  both : g.H Q w.n ∧ g.H Q (w.n+1)
  selected : ¬ Z w.n ∨ ¬ Z (w.n+1)

variable {g Q Z} {t v i j q r n m : ℕ} {w w' : Couple}

theorem Link.short (h : g.Link Q Z t n q) :
    ∃ e, g.Short Q q e ∧ q^(e+1) ∣ n := by
  obtain ⟨_,_,e,hit,dv⟩ := h
  exact ⟨e,hit.1,dv⟩

theorem Link.same (a : g.Link Q Z t n q) (b : g.Link Q Z v m q)
    (x : g.Window t) (y : g.Window v) : t = v := by
  obtain ⟨_,hi,_,u,_⟩ := a
  obtain ⟨_,hj,_,w,_⟩ := b
  exact (u.unique w x y hi hj).1

/-- Apply the five-center lemma without changing the short witnesses. -/
theorem make_pair (data : g.Compatible Q Z) (window : g.Window t)
    (lost : g.Lost Z t) (safe : ¬ g.Bad Q Z t) :
    ∃ w : Couple, w.t = t ∧ g.Pair Q Z w := by
  choose! q e hit using fun i (hi : Index i) => lost.hit data hi
  let f := fun i => (q i)^(e i+1)
  have res : g.d*t % 165 = 31 := window.mod
  have cop : ∀ i, Index i → (f i).Coprime 165 := fun i hi => (hit i hi).unit hi safe
  obtain ⟨n,i,j,⟨hi,hj,ne⟩,tight,a,b⟩ := FiveCenters.pair (Or.inl res) f cop
    (fun i hi => (hit i hi).divides)
  have diff : q i ≠ q j := by
    intro eq
    have other := hit j hj
    rw [← eq] at other
    exact ne ((hit i hi).unique other window window hi hj).2
  have low := window.bounds.1.trans_le tight.1
  have top := tight.2.trans window.bounds.2
  have left : g.H Q n := ⟨low.le,by omega,q i,e i,(hit i hi).1,a⟩
  have right : g.H Q (n+1) := ⟨by omega,top,q j,e j,(hit j hj).1,b⟩
  exact ⟨⟨t,n,q i,q j⟩,rfl,window,lost,tight,⟨i,hi,e i,hit i hi,a⟩,⟨j,hj,e j,hit j hj,b⟩,
    diff,⟨left,right⟩,data.cover n left right⟩

theorem Pair.by_base (p : g.Pair Q Z w) (hq : q ∈ w.bases) :
    ∃ n, g.Link Q Z w.t n q := by
  simp only [Couple.bases,mem_insert,mem_singleton] at hq
  rcases hq with rfl|rfl
  · exact ⟨_,p.left⟩
  · exact ⟨_,p.right⟩

theorem Pair.by_site (p : g.Pair Q Z w) (hn : n ∈ w.ends) :
    0 < n ∧ n ≤ g.N ∧ ∃ q ∈ w.bases, g.Link Q Z w.t n q := by
  have low := p.window.bounds.1.trans_le p.range.1
  have top := p.both.2.2.1
  simp only [Couple.ends,mem_insert,mem_singleton] at hn
  rcases hn with rfl|rfl
  · exact ⟨by omega,by omega,_,by simp [Couple.bases],p.left⟩
  · exact ⟨by omega,top,_,by simp [Couple.bases],p.right⟩

theorem Pair.bases (a : g.Pair Q Z w) (b : g.Pair Q Z w') (ne : w.t ≠ w'.t) :
    Disjoint w.bases w'.bases := by
  apply disjoint_left.mpr
  intro q ha hb
  obtain ⟨_,u⟩ := a.by_base ha
  obtain ⟨_,v⟩ := b.by_base hb
  exact ne (u.same v a.window b.window)

theorem Pair.ends (a : g.Pair Q Z w) (b : g.Pair Q Z w') (ne : w.t ≠ w'.t) :
    Disjoint w.ends w'.ends := by
  apply disjoint_left.mpr
  intro n ha hb
  obtain ⟨pos,top,q,hq,u⟩ := a.by_site ha
  obtain ⟨_,_,r,hr,v⟩ := b.by_site hb
  obtain ⟨_,h,dv⟩ := u.short
  obtain ⟨_,k,dw⟩ := v.short
  have eq := h.common k pos top dv dw
  exact disjoint_left.mp (a.bases b ne) hq (eq.symm ▸ hr)

end Level

end Gap287.G23.Five
end
