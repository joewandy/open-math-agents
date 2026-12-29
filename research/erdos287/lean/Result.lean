import CellOne
import CellTwo
import Applications

/-!
Apply the certified intervals to actual exact lists. These theorems do
not require that the list have minimum width or even that its gaps be small.
-/
namespace Gap287.G24.Contact
open Finset

variable {e p q A M d r s : ℕ}

set_option exponentiation.threshold 80000
set_option maxRecDepth 150000

theorem uniform (lo : 2^17000 ≤ M) (hi : M ≤ 2^34000) (heither : e = 1 ∨ e = 2) :
    Separated e M := by
  have top : M < 2^34001 := hi.trans_lt (by decide +kernel)
  rcases heither with rfl | rfl
  · exact full1 M lo top
  · exact full2 M lo top

/-- The two contacts can be at arbitrary multiples of the two endpoint
    powers. A and M themselves ensure the rows are activated. -/
theorem no_shared_factor {S : Finset ℕ}
    (lo : 2^17000 ≤ M) (hi : M ≤ 2^34000) (heither : e = 1 ∨ e = 2)
    (unit : mass S = 1) (bounds : ∀ z ∈ S, 0 < z ∧ z ≤ M) (first : A ∈ S) (last : M ∈ S)
    (ne : p ≠ q) (hp : p.Prime) (hq : q.Prime) (left : p^e ∣ A) (right : q^e ∣ M)
    (sp : Short e M p) (sq : Short e M q) (lg : M < (reach e M+1)*d)
    (c : Touch e M p d) (f : Touch e M q d) : False :=
  exact_disconnected unit bounds (uniform lo hi heither) (by omega)
    ne hp hq first last left right sp sq lg c f

/-- Even after multiplication by different small integers, the endpoints
    must remain separated. -/
theorem endpoints_apart {S : Finset ℕ}
    (lo : 2^17000 ≤ M) (hi : M ≤ 2^34000) (heither : e = 1 ∨ e = 2)
    (unit : mass S = 1) (bounds : ∀ z ∈ S, 0 < z ∧ z ≤ M) (first : A ∈ S) (last : M ∈ S)
    (ne : p ≠ q) (hp : p.Prime) (hq : q.Prime) (left : p^e ∣ A) (right : q^e ∣ M)
    (sp : Short e M p) (sq : Short e M q)
    (rn : 0 < r) (sn : 0 < s) (rl : r ≤ reach e M) (sl : s ≤ reach e M) :
    length e M*reach e M < (A*r-M*s)+(M*s-A*r) :=
  exact_distance unit bounds (uniform lo hi heither) (by omega)
    ne hp hq first last left right sp sq rn sn rl sl

#print axioms uniform
#print axioms no_shared_factor
#print axioms endpoints_apart
end Gap287.G24.Contact
