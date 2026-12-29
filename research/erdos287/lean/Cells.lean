import Active

/-!
Uniform in the maximum and in both bases. A witness applies to every
integer maximum in an entire interval of binary exponents.
-/
namespace Gap287.G24.Contact
open G23.RenewRow

def limit (e b : ℕ) := 7*b/(10*e)
def allowance (e b : ℕ) := 2^(b/(20*e))
def length (e M : ℕ) := limit e (M.log2+1)
def reach (e M : ℕ) := allowance e (M.log2+1)
def Short (e M p : ℕ) : Prop := M < (length e M+1)*p^e

def Separated (e M : ℕ) : Prop :=
  2 ≤ length e M ∧
  ∀ p q : ℕ, p ≠ q → Active e M p → Active e M q → Short e M p → Short e M q →
  ∀ i j : ℕ, 0 < i → 0 < j → i ≤ length e M*reach e M → j ≤ length e M*reach e M →
    p^e*i ≤ q^e*j+length e M*reach e M →
    q^e*j ≤ p^e*i+length e M*reach e M → False

def Window (e a b : ℕ) : Prop := ∀ M, 2^a ≤ M → M < 2^b → Separated e M

structure Data where
  D : ℕ
  E : ℕ
  u : ℕ
  v : ℕ
  w : ℕ
  r : ℕ

def test (P C H B e u v w r : ℕ) : Bool :=
  decide (0 < u) && decide (P ∣ u*C^e+v) &&
  decide (u*(H^(2*e+2)*B)+v*(H^(e+2)*B) < P) &&
  decide (0 < w) && decide (r ≤ w*C^e) && decide (P ∣ w*C^e-r) &&
  decide (w*(H^(2*e+2)*B)+r*(H^(e+2)*B) < P)

theorem test_sound {P C H B e u v w r : ℕ} (t : test P C H B e u v w r = true) :
    Both P C H B e := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at t
  obtain ⟨⟨⟨⟨⟨⟨up,un⟩,us⟩,wp⟩,ge⟩,wn⟩,ws⟩ := t
  refine ⟨⟨u,v,by exact_mod_cast up,by positivity,by exact_mod_cast un,by exact_mod_cast us⟩,
    ⟨w,r,by exact_mod_cast wp,by positivity,?_,by exact_mod_cast ws⟩⟩
  have dv := Int.natCast_dvd_natCast.mpr wn
  rw [Nat.cast_sub ge,Nat.cast_mul,Nat.cast_pow] at dv
  rw [mul_neg,add_comm,← sub_eq_add_neg,← neg_sub]
  exact dvd_neg.mpr dv

def valid (e a b : ℕ) (z : Data) : Bool :=
  let K := limit e b
  let F := 2^(a/e-16)
  let P := z.D/z.E
  let C := whole z.D K
  let B := K*allowance e b
  decide (0 < e) && decide (2 ≤ limit e a) && decide ((K+1)*F^e ≤ 2^a) &&
  decide (B < F) && decide (0 < P) && decide (P < F) &&
  decide (0 < z.D) && decide (0 < z.E) && decide (z.D = P*z.E) &&
  check z.D K && check z.E (K/2) && test P C (C/F) B e z.u z.v z.w z.r

variable {a b c e M K F p : ℕ}

theorem base_bound (low : (K+1)*F^e ≤ 2^a)
    (hi : 2^a ≤ M) (upper : M < (K+1)*p^e) : F ≤ p := by
  by_contra! h
  have := Nat.mul_le_mul_left (K+1) (Nat.pow_le_pow_left h.le e)
  exact upper.not_ge (this.trans (low.trans hi))

theorem cell {z : Data} (h : valid e a b z = true) : Window e a b := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨he, kl⟩, low⟩, bound⟩, pp⟩, small⟩, dp⟩, ep⟩, eq⟩, cd⟩, ce⟩, tst⟩ := h
  intro M hm hi
  have pos : 0 < M := lt_of_lt_of_le (pow_pos (by decide : 0 < (2:ℕ)) a) hm
  have le : M.log2+1 ≤ b := (Nat.log2_lt pos.ne').mpr hi
  have la : a ≤ M.log2+1 := by
    by_contra! h
    exact (Nat.lt_log2_self (n := M)).not_ge
      ((Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) h.le).trans hm)
  have up : length e M ≤ limit e b :=
    Nat.div_le_div_right (Nat.mul_le_mul_left _ le)
  have size : length e M * reach e M ≤ limit e b * allowance e b :=
    Nat.mul_le_mul up (Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right le))
  refine ⟨kl.trans (Nat.div_le_div_right (Nat.mul_le_mul_left _ la)),?_⟩
  intro p q ne rp rq sh sq i j ip jp ib jb close other
  have sp : M < (limit e b+1)*p^e :=
    lt_of_lt_of_le sh (Nat.mul_le_mul_right _ (Nat.add_le_add_right up _))
  have ss : M < (limit e b+1)*q^e :=
    lt_of_lt_of_le sq (Nat.mul_le_mul_right _ (Nat.add_le_add_right up _))
  exact far rp rq ne he ⟨dp,check_sound cd⟩ ⟨ep,check_sound ce⟩ eq pp small
    (base_bound low hm sp) (base_bound low hm ss) sp ss (test_sound tst) bound
    ip jp (ib.trans size) (jb.trans size)
    (close.trans (Nat.add_le_add_left size _)) (other.trans (Nat.add_le_add_left size _))

theorem join (left : Window e a b) (right : Window e b c) : Window e a c := by
  intro M lo hi
  rcases lt_or_ge M (2^b) with h | h
  · exact left M lo h
  · exact right M h hi

#print axioms test_sound
#print axioms base_bound
#print axioms cell
#print axioms join
end Gap287.G24.Contact
