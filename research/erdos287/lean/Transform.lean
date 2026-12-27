import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

/-! Two oppositely marked neighbors produce consecutive marked integers
in a lower interval. The argument retains the original marker on each
side, without assuming uniqueness of a factor or primality of the
other factors. -/

namespace Gap287.G23.Signs

def Marked (M : ℕ → Prop) (n : ℕ) : Prop := ∃ R, M R ∧ R ∣ n
def Pair (M : ℕ → Prop) (N : ℕ) : Prop :=
  ∃ y, 3*N ≤ 8*y ∧ 2*(y+1) ≤ N ∧ Marked M y ∧ Marked M (y+1)

def High (N z : ℕ) : Prop := 78*N ≤ 100*z ∧ 100*z ≤ 88*N

variable {d i j t a b x y N R S : ℕ} {M : ℕ → Prop}

theorem High.positive (h : High N a) (large : 67 ≤ N) : 0 < a := by
  have := h.1
  omega

/-- The incoming divisor also clears the opposite neighbor. -/
theorem other_neighbor (pos : 0 < d*j*t) (cong : i+j ∣ d*i*t+1) :
    i+j ∣ d*j*t-1 := by
  apply (Nat.dvd_add_iff_right cong).mpr
  rw [show d*i*t+1+(d*j*t-1) = d*i*t+d*j*t by omega]
  exact ⟨d*t,by ring⟩

theorem descend (cong : i+j ∣ a) (cop : Nat.Coprime R (i+j)) (hit : R ∣ a) :
    R ∣ j*a/(i+j) := by
  apply cop.dvd_of_dvd_mul_left
  rw [Nat.mul_div_cancel' (dvd_mul_of_dvd_right cong j)]
  exact dvd_mul_of_dvd_right hit _

/-- With a = dit and b = djt, the lower output is the one from b. -/
theorem successor (p : 0 < i+j) (pos : 0 < b) (balance : j*a = i*b)
    (hx : (i+j)*x = j*(a+1)) (hy : (i+j)*y = i*(b-1)) : x = y+1 := by
  apply Nat.eq_of_mul_eq_mul_left p
  rw [hx,Nat.mul_add (i+j),hy,Nat.mul_one,Nat.mul_add j,Nat.mul_one,balance]
  rw [show i*b = i*(b-1)+i by
    calc
      _ = i*((b-1)+1) := by rw [Nat.sub_add_cancel pos]
      _ = _ := by ring]
  omega

/-- Integer forms of 0.375N ≤ y and y+1 ≤ 0.5N. -/
theorem middle (large : 67 ≤ N) (p : 0 < i+j) (ha : High N a) (hb : High N b)
    (balance : j*a = i*b) (hx : (i+j)*(y+1) = j*(a+1))
    (hy : (i+j)*y = i*(b-1)) : 3*N ≤ 8*y ∧ 2*(y+1) ≤ N := by
  have lo : 78*N ≤ 200*(y+1) := by
    apply Nat.le_of_mul_le_mul_left _ p
    calc
      _ = j*(78*N)+i*(78*N) := by ring
      _ ≤ j*(100*a)+i*(100*b) := Nat.add_le_add
        (Nat.mul_le_mul_left _ ha.1) (Nat.mul_le_mul_left _ hb.1)
      _ = 100*(j*a)+100*(i*b) := by ring
      _ = 200*(j*a) := by rw [← balance]; ring
      _ ≤ 200*(j*(a+1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = _ := by rw [← hx]; ring
  have hi : 200*y ≤ 88*N := by
    apply Nat.le_of_mul_le_mul_left _ p
    calc
      _ = 200*(i*(b-1)) := by rw [← hy]; ring
      _ ≤ 200*(i*b) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = 100*(j*a)+100*(i*b) := by rw [balance]; ring
      _ = j*(100*a)+i*(100*b) := by ring
      _ ≤ j*(88*N)+i*(88*N) := Nat.add_le_add
        (Nat.mul_le_mul_left _ ha.2) (Nat.mul_le_mul_left _ hb.2)
      _ = _ := by ring
  constructor <;> omega

theorem transform (large : 67 ≤ N) (ha : High N (d*i*t)) (hb : High N (d*j*t))
    (cong : i+j ∣ d*i*t+1) (cr : R.Coprime (i+j)) (cs : S.Coprime (i+j))
    (plus : R ∣ d*i*t+1) (minus : S ∣ d*j*t-1) :
    let x := j*(d*i*t+1)/(i+j)
    let y := i*(d*j*t-1)/(i+j)
    x = y+1 ∧ 3*N ≤ 8*y ∧ 2*x ≤ N ∧ R ∣ x ∧ S ∣ y := by
  intro x y
  have ip : 0 < i := Nat.pos_of_mul_pos_left
    (Nat.pos_of_mul_pos_right (ha.positive large))
  have p : 0 < i+j := by omega
  have mirror := other_neighbor (hb.positive large) cong
  have b : j*(d*i*t) = i*(d*j*t) := by ring
  have hx : (i+j)*x = j*(d*i*t+1) := Nat.mul_div_cancel' (dvd_mul_of_dvd_right cong j)
  have hy : (i+j)*y = i*(d*j*t-1) := Nat.mul_div_cancel' (dvd_mul_of_dvd_right mirror i)
  have eq := successor p (hb.positive large) b hx hy
  have bounds := middle large p ha hb b (eq ▸ hx) hy
  have left : S ∣ y := by
    apply cs.dvd_of_dvd_mul_left
    rw [hy]
    exact dvd_mul_of_dvd_right minus _
  exact ⟨eq,bounds.1,by rw [eq]; exact bounds.2,descend cong cr plus,left⟩

theorem pair_of_cross (large : 67 ≤ N) (ha : High N (d*i*t)) (hb : High N (d*j*t))
    (cong : i+j ∣ d*i*t+1) (cop : ∀ R, M R → R.Coprime (i+j))
    (plus : Marked M (d*i*t+1)) (minus : Marked M (d*j*t-1)) : Pair M N := by
  obtain ⟨R,hr,r⟩ := plus
  obtain ⟨S,hs,s⟩ := minus
  obtain ⟨eq,lo,hi,right,left⟩ := transform large ha hb cong (cop R hr) (cop S hs) r s
  rw [eq] at hi right
  exact ⟨_,lo,hi,⟨S,hs,left⟩,⟨R,hr,right⟩⟩

#print axioms High.positive
#print axioms other_neighbor
#print axioms descend
#print axioms successor
#print axioms middle
#print axioms transform
#print axioms pair_of_cross
end Gap287.G23.Signs
