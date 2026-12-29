import Result
import LocalRange

/-!
A chain of three contacts already forces an unconditional local obstruction.
The only inputs to the criterion are arithmetic facts about the sites.
It needs no assumptions about which rows a putative counterexample uses.
-/

namespace Gap287.G24.Contact
open G23 Finset
variable {e M p q r s x y : ℕ}

/-- A contact inside the strip forced by mass. -/
def Edge (e M p q : ℕ) : Prop :=
  ∃ x y, p^e ∣ x ∧ q^e ∣ y ∧ 2 ≤ x ∧ 2 ≤ y ∧ x ≤ M ∧ y ≤ M ∧
    ((x+1 = y ∧ M ≤ 2718*x/1000) ∨ (y+1 = x ∧ M ≤ 2718*y/1000))

theorem reverse (h : Edge e M p q) : Edge e M q p := by
  obtain ⟨x,y,u,v,xp,yp,xl,yl,t⟩ := h
  exact ⟨y,x,v,u,yp,xp,yl,xl,t.symm⟩

theorem touch (h : Edge e M p q) : Touch e M p (q^e) := by
  obtain ⟨x,y,u,⟨n,rfl⟩,xp,yp,xl,yl,t⟩ := h
  exact ⟨x,n,by omega,xl,u,Nat.pos_of_mul_pos_left (by omega : 0 < q^e*n),yl,by omega⟩

theorem inactive (hp : p.Prime) (he : 0 < e) (off : ¬Active e M p) (div : p^e ∣ x) :
    LocalPower.Excluded M x := by
  have no : ¬ ∀ K D : ℕ, RenewRow.Cap K D → M < (K+1)*p^e →
      ∃ J : Finset ℕ, J ⊆ Icc 1 K ∧ J.Nonempty ∧ p ∣ ∑ j ∈ J, D/j :=
    fun a => off ⟨hp,a⟩
  push Not at no
  obtain ⟨K,D,cap,upper,bad⟩ := no
  exact LocalPower.top_of_subsets hp he upper div
    (fun _ hj => cap.clears _ (mem_Icc.mp hj).1 (mem_Icc.mp hj).2) bad

theorem covered (he : 0 < e) (hp : p.Prime) (hq : q.Prime)
    (h : Edge e M p q) (nf : ¬LocalRange.Fixed M) : Active e M p ∨ Active e M q := by
  by_contra! off
  obtain ⟨x,y,u,v,xp,yp,xl,yl,t⟩ := h
  have a := inactive hp he off.1 u
  have b := inactive hq he off.2 v
  apply nf
  rcases t with ⟨hxy,w⟩ | ⟨hyx,w⟩
  · refine ⟨x,by omega, LocalRange.harmonic (by omega) xl w,?_⟩
    intro z hz
    rcases hz with hz | hz
    · exact hz.symm ▸ a
    · rw [hxy] at hz
      exact hz.symm ▸ b
  · refine ⟨y,by omega, LocalRange.harmonic (by omega) yl w,?_⟩
    intro z hz
    rcases hz with hz | hz
    · exact hz.symm ▸ b
    · rw [hyx] at hz
      exact hz.symm ▸ a

theorem not_both (sep : Separated e M) (ne : p ≠ q)
    (sp : Short e M p) (sq : Short e M q)
    (h : Edge e M p q) (a : Active e M p) (b : Active e M q) : False := by
  obtain ⟨x,y,u,v,xp,yp,xl,yl,t⟩ := h
  have pos : 0 < reach e M := pow_pos (by decide) _
  have two := sep.1
  have big : 0 < length e M*reach e M := Nat.mul_pos (by omega) pos
  apply dilate (r := 1) (s := 1) sep ne a b sp sq u v (by omega) (by omega)
    xl yl (by decide) (by decide) pos pos <;> simp only [mul_one] <;> omega

theorem centre (sep : Separated e M) (he : 0 < e) (wide : length e M ≤ reach e M)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (ne : p ≠ r)
    (sp : Short e M p) (sq : Short e M q) (sr : Short e M r)
    (a : Edge e M p q) (b : Edge e M q r) (nf : ¬LocalRange.Fixed M) : Active e M q := by
  by_contra off
  have lg : M < (reach e M+1)*q^e :=
    lt_of_lt_of_le sq (Nat.mul_le_mul_right _ (Nat.add_le_add_right wide _))
  exact disconnected sep ne ((covered he hp hq a nf).resolve_right off)
    ((covered he hq hr b nf).resolve_left off) sp sr lg (touch a) (touch (reverse b))

set_option exponentiation.threshold 80000
set_option maxRecDepth 180000

theorem wide (lo : 2^17000 ≤ M) (hi : M ≤ 2^34000) (ex : e = 1 ∨ e = 2) :
    length e M ≤ reach e M := by
  have pos : 0 < M := lt_of_lt_of_le (pow_pos (by decide : 0 < (2:ℕ)) 17000) lo
  have top : M.log2 < 34001 := (Nat.log2_lt pos.ne').mpr (hi.trans_lt (by decide +kernel))
  have low : 17000 ≤ M.log2 := le_of_not_gt fun h =>
    (Nat.log2_lt pos.ne').mp h |>.not_ge lo
  have up : length e M ≤ 23801 := by
    unfold length limit
    rcases ex with rfl | rfl <;> omega
  have down : 2^425 ≤ reach e M := by
    apply Nat.pow_le_pow_right (by decide)
    rcases ex with rfl | rfl <;> omega
  exact up.trans ((by decide +kernel : 23801 ≤ 2^425).trans down)

/-- Three successive contacts, four labels. The two internal labels must
    be active if the fixed obstruction fails, in contradiction to separation. -/
theorem chain (lo : 2^17000 ≤ M) (hi : M ≤ 2^34000) (ex : e = 1 ∨ e = 2)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (pr : p ≠ r) (qs : q ≠ s) (qr : q ≠ r)
    (sp : Short e M p) (sq : Short e M q) (sr : Short e M r) (ss : Short e M s)
    (a : Edge e M p q) (b : Edge e M q r) (c : Edge e M r s) : LocalRange.Fixed M := by
  have sep := uniform lo hi ex
  have big := wide lo hi ex
  by_contra nf
  exact not_both sep qr sq sr b
    (centre sep (by omega) big hp hq hr pr sp sq sr a b nf)
    (centre sep (by omega) big hq hr hs qs sq sr ss b c nf)

#print axioms reverse
#print axioms touch
#print axioms inactive
#print axioms covered
#print axioms not_both
#print axioms centre
#print axioms wide
#print axioms chain
end Gap287.G24.Contact
