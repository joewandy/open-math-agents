import Cells

/-!
Convert separation to distance of actual sites, even after independent
small integer dilations, and to exclusion of contacts through a common
large factor. Neither intermediate multiple needs to be selected.
-/
namespace Gap287.G24.Contact

variable {e M x y p q d m n r s : ℕ}

theorem short_bound (h : Short e M p) (le : p^e*m ≤ M) : m ≤ length e M := by
  by_contra! big
  have low : (length e M+1)*p^e ≤ m*p^e := Nat.mul_le_mul_right _ big
  rw [mul_comm m] at low
  exact (show M < (length e M+1)*p^e from h).not_ge (low.trans le)

theorem dilate (sep : Separated e M) (ne : p ≠ q) (rp : Active e M p)
    (rq : Active e M q) (sp : Short e M p) (sq : Short e M q)
    (dx : p^e ∣ x) (dy : q^e ∣ y) (xp : 0 < x) (yp : 0 < y)
    (xl : x ≤ M) (yl : y ≤ M) (rn : 0 < r) (sn : 0 < s)
    (rl : r ≤ reach e M) (sl : s ≤ reach e M)
    (lt : x*r ≤ y*s + length e M*reach e M)
    (gt : y*s ≤ x*r + length e M*reach e M) : False := by
  obtain ⟨i,rfl⟩ := dx
  obtain ⟨j,rfl⟩ := dy
  exact sep.2 p q ne rp rq sp sq (i*r) (j*s)
    (Nat.mul_pos (Nat.pos_of_mul_pos_left xp) rn)
    (Nat.mul_pos (Nat.pos_of_mul_pos_left yp) sn)
    (Nat.mul_le_mul (short_bound sp xl) rl) (Nat.mul_le_mul (short_bound sq yl) sl)
    (by rwa [← mul_assoc,← mul_assoc]) (by rwa [← mul_assoc,← mul_assoc])

/-- A contact on the ambient span through M. -/
def Touch (e M p d : ℕ) : Prop :=
  ∃ x m : ℕ, 0 < x ∧ x ≤ M ∧ p^e ∣ x ∧ 0 < m ∧ d*m ≤ M ∧
    (x+1 = d*m ∨ d*m+1 = x)

theorem cofactor (lg : M < (reach e M+1)*d) (le : d*m ≤ M) : m ≤ reach e M := by
  by_contra! big
  have low : (reach e M+1)*d ≤ m*d := Nat.mul_le_mul_right _ big
  rw [mul_comm m] at low
  exact lg.not_ge (low.trans le)

theorem meet {B : ℕ} (a : x ≤ d*m+1) (b : d*n ≤ y+1) (size : m+n ≤ B) :
    x*n ≤ y*m+B := by
  calc
    x*n ≤ (d*m+1)*n := Nat.mul_le_mul_right _ a
    _ = (d*n)*m+n := by ring
    _ ≤ (y+1)*m+n := Nat.add_le_add_right (Nat.mul_le_mul_right _ b) _
    _ = y*m+(m+n) := by ring
    _ ≤ y*m+B := Nat.add_le_add_left size _

theorem disconnected (sep : Separated e M) (ne : p ≠ q) (rp : Active e M p)
    (rq : Active e M q) (sp : Short e M p) (sq : Short e M q)
    (lg : M < (reach e M+1)*d) (first : Touch e M p d) (last : Touch e M q d) :
    False := by
  obtain ⟨x,m,xp,xl,dx,mp,ml,hx⟩ := first
  obtain ⟨y,n,yp,yl,dy,np,nl,hy⟩ := last
  have mu := cofactor lg ml
  have nu := cofactor lg nl
  have sum : m+n ≤ length e M*reach e M := by
    apply le_trans _ (Nat.mul_le_mul_right _ sep.1)
    omega
  apply dilate sep ne rp rq sp sq dx dy xp yp xl yl np mp nu mu
  · exact meet (d := d) (by omega) (by omega) sum
  · exact meet (d := d) (by omega) (by omega) ((add_comm n m).le.trans sum)

/-- The order of membership and contact testing is unrestricted. -/
theorem exact_disconnected {S : Finset ℕ} (unit : mass S = 1)
    (bounds : ∀ z ∈ S, 0 < z ∧ z ≤ M) (sep : Separated e M) (he : 0 < e)
    (ne : p ≠ q) (hp : p.Prime) (hq : q.Prime)
    (xs : x ∈ S) (ys : y ∈ S) (dx : p^e ∣ x) (dy : q^e ∣ y)
    (sp : Short e M p) (sq : Short e M q) (lg : M < (reach e M+1)*d)
    (first : Touch e M p d) (last : Touch e M q d) : False :=
  disconnected sep ne (active unit bounds hp he xs dx) (active unit bounds hq he ys dy)
    sp sq lg first last

theorem exact_distance {S : Finset ℕ} (unit : mass S = 1)
    (bounds : ∀ z ∈ S, 0 < z ∧ z ≤ M) (sep : Separated e M) (he : 0 < e)
    (ne : p ≠ q) (hp : p.Prime) (hq : q.Prime)
    (xs : x ∈ S) (ys : y ∈ S) (dx : p^e ∣ x) (dy : q^e ∣ y)
    (sp : Short e M p) (sq : Short e M q)
    (rn : 0 < r) (sn : 0 < s) (rl : r ≤ reach e M) (sl : s ≤ reach e M) :
    length e M*reach e M < (x*r-y*s)+(y*s-x*r) := by
  have no := dilate (x := x) (y := y) sep ne
    (active unit bounds hp he xs dx) (active unit bounds hq he ys dy)
    sp sq dx dy (bounds x xs).1 (bounds y ys).1 (bounds x xs).2 (bounds y ys).2 rn sn rl sl
  by_contra! small
  exact no (by omega) (by omega)

#print axioms short_bound
#print axioms dilate
#print axioms cofactor
#print axioms meet
#print axioms disconnected
#print axioms exact_disconnected
#print axioms exact_distance
end Gap287.G24.Contact
