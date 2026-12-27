import Transform

/-! A right mark forbids the next left mark. The conclusion applies
to arbitrary subintervals as well as the equal halves of the path. -/

namespace Gap287.G23.Signs

/-- Exact integer form of .0391 (N/d)/m ≤ t ≤ .0398 (N/d)/m. -/
def Window (N d m t : ℕ) : Prop :=
  391*N ≤ 10000*(d*m*t) ∧ 10000*(d*m*t) ≤ 398*N

def Left (M : ℕ → Prop) (d t i : ℕ) := Marked M (d*i*t-1)
def Right (M : ℕ → Prop) (d t i : ℕ) := Marked M (d*i*t+1)
def Clear (M : ℕ → Prop) (d t i : ℕ) := ¬Left M d t i ∧ ¬Right M d t i

def Chain (M : ℕ → Prop) (N d m t : ℕ) : Prop :=
  ∀ i, 20*m ≤ i → i+1 < 22*m → Right M d t i → Left M d t (i+1) → Pair M N

def Blocked (M : ℕ → Prop) (d m t : ℕ) : Prop :=
  ∀ i, 20*m ≤ i → i < 22*m → Left M d t i ∨ Right M d t i

def Locked (M : ℕ → Prop) (d m t : ℕ) : Prop :=
  (∀ i, 20*m ≤ i → i < 21*m → Left M d t i) ∨
  (∀ i, 21*m ≤ i → i < 22*m → Right M d t i)

variable {N d m t i a b : ℕ} {M : ℕ → Prop}

theorem Window.high (w : Window N d m t) (lo : 20*m ≤ i) (hi : i < 22*m) :
    High N (d*i*t) := by
  have a : 20*(d*m*t) ≤ d*i*t := by
    rw [show 20*(d*m*t) = d*(20*m)*t by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ lo)
  have b : d*i*t ≤ 22*(d*m*t) := by
    rw [show 22*(d*m*t) = d*(22*m)*t by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hi.le)
  obtain ⟨l,u⟩ := w
  constructor <;> omega

variable (h : Chain M N d m t) (none : ¬Pair M N)
include h none

theorem Chain.between (lo : 20*m ≤ a) (order : a ≤ b) (hi : b < 22*m)
    (noLeft : ¬Left M d t a) (noRight : ¬Right M d t b) :
    ∃ k, a ≤ k ∧ k ≤ b ∧ Clear M d t k := by
  by_contra no
  have force (k : ℕ) (l : a ≤ k) (u : k ≤ b) (off : ¬Left M d t k) : Right M d t k :=
    by_contra fun nr => no ⟨k,l,u,off,nr⟩
  have walk (k : ℕ) (l : a ≤ k) (u : k ≤ b) : Right M d t k := by
    induction k,l using Nat.le_induction with
    | base => exact force a le_rfl u noLeft
    | succ k l ih =>
      apply force _ (by omega) u
      exact fun left => none (h k (lo.trans l) (u.trans_lt hi) (ih (by omega)) left)
  exact noRight (walk b order le_rfl)

theorem Chain.lock (blocked : Blocked M d m t) : Locked M d m t := by
  unfold Locked
  by_contra! neg
  obtain ⟨⟨a,lo,mid,na⟩,⟨b,mid',hi,nb⟩⟩ := neg
  obtain ⟨k,l,u,nl,nr⟩ := h.between none lo (mid.le.trans mid') hi na nb
  exact (blocked k (lo.trans l) (u.trans_lt hi)).elim nl nr

theorem Chain.clear (first : ∃ a, 20*m ≤ a ∧ a < 21*m ∧ ¬Left M d t a)
    (last : ∃ b, 21*m ≤ b ∧ b < 22*m ∧ ¬Right M d t b) :
    ∃ k, 20*m ≤ k ∧ k < 22*m ∧ Clear M d t k := by
  obtain ⟨a,lo,mid,na⟩ := first
  obtain ⟨b,mid',hi,nb⟩ := last
  obtain ⟨k,l,u,ok⟩ := h.between none lo (mid.le.trans mid') hi na nb
  exact ⟨k,lo.trans l,u.trans_lt hi,ok⟩

#print axioms Window.high
#print axioms Chain.between
#print axioms Chain.lock
#print axioms Chain.clear
end Gap287.G23.Signs
