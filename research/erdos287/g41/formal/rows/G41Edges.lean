import G41Positions

/-! Products over unordered label pairs, and local conditions on a partial tuple. -/
namespace Gap287.G41.Setup
open Finset
set_option maxHeartbeats 1100000

def edges (m : ℕ) := ((range m) ×ˢ (range m)).filter fun e => e.1 < e.2
def diff (h : ℕ → ℕ) (e : ℕ × ℕ) := h e.2 - h e.1
def book (m : ℕ) (h : ℕ → ℕ) := ∏ e ∈ edges m, diff h e

/-- v is the reserved prime if present. v = 1 makes the reservation void. -/
structure Partial (k v m : ℕ) (h : ℕ → ℕ) : Prop where
  slots : ∀ i < m, Slot k i (h i)
  congruences : ∀ i < m, Match k i (h i)
  separated : ∀ p, p.Prime → 2*k < p → ∀ e ∈ edges m, p ∣ diff h e →
    k^5 < p ∧ p ≠ v ∧ ∀ f ∈ edges m, p ∣ diff h f → f = e

variable {k m v p i j : ℕ} {h : ℕ → ℕ} {e : ℕ × ℕ}

theorem memEdge : e ∈ edges m ↔ e.1 < e.2 ∧ e.2 < m := by
  simp only [edges,mem_filter,mem_product,mem_range]
  omega

theorem edgeCount (m : ℕ) : 2*(edges m).card + m = m^2 := by
  let U := (range m) ×ˢ (range m)
  have rev : (U.filter fun p => p.2 < p.1).card = (edges m).card := by
    refine card_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · intro e h
      obtain ⟨l,r⟩ := mem_product.mp (mem_filter.mp h).1
      exact mem_filter.mpr ⟨mem_product.mpr ⟨r,l⟩,(mem_filter.mp h).2⟩
    · intro e h
      obtain ⟨l,r⟩ := mem_product.mp (mem_filter.mp h).1
      exact mem_filter.mpr ⟨mem_product.mpr ⟨r,l⟩,(mem_filter.mp h).2⟩
    · exact fun _ _ => rfl
    · exact fun _ _ => rfl
  have diag : (U.filter fun p => p.1 = p.2).card = m := by
    rw [← card_range m]
    refine card_bij' (fun p _ => p.1) (fun i _ => (i,i)) ?_ ?_ ?_ ?_
    · exact fun _ h => (mem_product.mp (mem_filter.mp h).1).1
    · exact fun _ h => mem_filter.mpr ⟨mem_product.mpr ⟨h,h⟩,rfl⟩
    · exact fun p h => Prod.ext rfl (mem_filter.mp h).2
    · exact fun _ _ => rfl
  have tot : (edges m).card + (U.filter fun p => p.2 < p.1).card +
      (U.filter fun p => p.1 = p.2).card = U.card := by
    let V := U.filter fun p => p.1 ≠ p.2
    have a := card_filter_add_card_filter_not (s := V) (fun p => p.1 < p.2)
    have b := card_filter_add_card_filter_not (s := U) (fun p => p.1 = p.2)
    have left : V.filter (fun p => p.1 < p.2) = edges m := by
      ext p
      simp only [V,edges,U,mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.ne⟩,h.2⟩⟩
    have right : V.filter (fun p => ¬p.1 < p.2) = U.filter (fun p => p.2 < p.1) := by
      ext p
      simp only [V,mem_filter]
      exact ⟨fun h => ⟨h.1.1,lt_of_le_of_ne (le_of_not_gt h.2) h.1.2.symm⟩,
        fun h => ⟨⟨h.1,h.2.ne'⟩,h.2.not_gt⟩⟩
    rw [left,right] at a
    rw [a,add_comm]
    exact b
  rw [rev,diag, show U.card = m*m by simp [U]] at tot
  rw [two_mul,sq]
  exact tot

theorem incl (hi : i < m) (hj : j < m) (ne : i ≠ j) :
    (min i j,max i j) ∈ edges m := by
  rw [memEdge]
  dsimp
  omega

theorem edgeBound (hk : 10000 ≤ k) (div : 11 ∣ k) (sub : m ≤ k)
    (ok : Partial k v m h) (he : e ∈ edges m) :
    0 < diff h e ∧ S₀ k < 2*diff h e ∧ diff h e < k^(902*k) := by
  obtain ⟨ij,jm⟩ := memEdge.mp he
  obtain ⟨lt,sep⟩ := apart hk ij (ok.slots _ (ij.trans jm)) (ok.slots _ jm)
  exact ⟨Nat.sub_pos_of_lt lt,sep,(Nat.sub_le ..).trans_lt
    ((cap hk div (jm.trans_le sub) (ok.slots _ jm)).trans (sizeS hk).2)⟩

theorem bookBudget (hk : 10000 ≤ k) (div : 11 ∣ k) (sub : m ≤ k)
    (ok : Partial k v m h) : 0 < book m h ∧ (book m h)^2 ≤ k^(902*k^3) := by
  constructor
  · exact prod_pos fun _ he => (edgeBound hk div sub ok he).1
  · have bound := prod_le_pow_card (edges m) (diff h) (k^(902*k))
      (fun _ he => (edgeBound hk div sub ok he).2.2.le)
    apply (Nat.pow_le_pow_left bound _).trans
    rw [← pow_mul, ← pow_mul]
    apply Nat.pow_le_pow_right (by omega)
    have c : 2*(edges m).card ≤ k^2 := by
      have up := Nat.pow_le_pow_left sub 2
      have eq := edgeCount m
      omega
    linarith only [Nat.mul_le_mul_left (902*k) c]

theorem dividesBook (he : e ∈ edges m) (d : p ∣ diff h e) : p ∣ book m h :=
  d.trans (dvd_prod_of_mem (diff h) he)

theorem shared (hi : i < m) (hj : j < m) (ne : i ≠ j)
    (equal : h i ≡ h j [MOD p]) : p ∣ book m h := by
  apply dividesBook (h := h) (incl hi hj ne)
  unfold diff
  rcases lt_or_gt_of_ne ne with lt|gt
  · rw [min_eq_left lt.le,max_eq_right lt.le]
    by_cases cmp : h i ≤ h j
    · exact (Nat.modEq_iff_dvd' cmp).mp equal
    simp [Nat.sub_eq_zero_of_le (le_of_not_ge cmp)]
  · rw [min_eq_right gt.le,max_eq_left gt.le]
    by_cases cmp : h j ≤ h i
    · exact (Nat.modEq_iff_dvd' cmp).mp equal.symm
    simp [Nat.sub_eq_zero_of_le (le_of_not_ge cmp)]

#print axioms memEdge
#print axioms edgeCount
#print axioms incl
#print axioms edgeBound
#print axioms bookBudget
#print axioms dividesBook
#print axioms shared
end Gap287.G41.Setup
