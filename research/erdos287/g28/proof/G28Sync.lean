import G28Min

/-! Simultaneous near-coincidences of powers by integer pigeonholing.
No real logarithm, rational independence or unproved prime supply is needed. -/

namespace Gap287.G28

private theorem bin_bound {x p P B : ℕ} (hp : 1 < p)
    (lt : p < P) (hb : 0 < B) : B*x / (p ^ Nat.log p x) < B*P := by
  rw [Nat.div_lt_iff_lt_mul (pow_pos (by omega : 0 < p) _),Nat.mul_assoc]
  apply Nat.mul_lt_mul_of_pos_left _ hb
  have h := Nat.lt_pow_succ_log_self hp x
  rw [pow_succ'] at h
  exact h.trans_le (Nat.mul_le_mul_right _ lt.le)

private theorem bin_order {x y u v B : ℕ} (hu : 0 < u) (hv : 0 < v)
    (le : u ≤ x) (eq : B*x/u = B*y/v) :
    B*y*u < (B+1)*x*v := by
  have h := Nat.lt_mul_div_succ (B*y) hv
  rw [← eq,Nat.mul_comm v] at h
  calc
    _ < (B*x/u+1)*v*u := Nat.mul_lt_mul_of_pos_right h hu
    _ = (B*x/u*u+u)*v := by ring
    _ ≤ (B*x+x)*v := Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.div_mul_le_self _ _) le)
    _ = _ := by ring

private theorem ratio {A p i j B : ℕ} (base : 0 < A) (hp : 1 < p) (lt : i < j)
    (eq : B*A^i/(p^Nat.log p (A^i)) = B*A^j/(p^Nat.log p (A^j))) :
    ∃ a : ℕ, B*A^(j-i) < (B+1)*p^a ∧ B*p^a < (B+1)*A^(j-i) := by
  let x := A^i
  let y := A^j
  let u := p^Nat.log p x
  let v := p^Nat.log p y
  have px : 0 < x := pow_pos base _
  have py : 0 < y := pow_pos base _
  have pu : 0 < u := pow_pos (by omega : 0 < p) _
  have pv : 0 < v := pow_pos (by omega : 0 < p) _
  have h₁ := bin_order pu pv (Nat.pow_log_le_self _ px.ne') eq
  have h₂ := bin_order pv pu (Nat.pow_log_le_self _ py.ne') eq.symm
  have monotone : x ≤ y := Nat.pow_le_pow_right base lt.le
  let a := Nat.log p y - Nat.log p x
  have yx : y = A^(j-i)*x := (Nat.pow_sub_mul_pow _ lt.le).symm
  have vu : v = p^a*u := (Nat.pow_sub_mul_pow _ (Nat.log_mono_right monotone)).symm
  change B*y*u < (B+1)*x*v at h₁
  change B*x*v < (B+1)*y*u at h₂
  rw [yx,vu] at h₁ h₂
  refine ⟨a,Nat.lt_of_mul_lt_mul_right (a := x*u) ?_,
    Nat.lt_of_mul_lt_mul_right (a := x*u) ?_⟩
  · convert h₁ using 1 <;> ring
  · convert h₂ using 1 <;> ring

/-- For every base below P, the same A^d lies within a relative factor
1+1/B of a power. Only d is shared across the coordinates. -/
theorem synchronize {A P B : ℕ} (base : 0 < A) (size : 0 < P) (hb : 0 < B) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ (B*P)^P ∧
      ∀ p : ℕ, 1 < p → p < P →
        ∃ a : ℕ, B*A^d < (B+1)*p^a ∧ B*p^a < (B+1)*A^d := by
  let f : Fin ((B*P)^P+1) → Fin P → Fin (B*P) := fun i p =>
    if h : 1 < p.val then
      ⟨B*A^i.val/(p.val^Nat.log p.val (A^i.val)),bin_bound (x := A^i.val) h p.isLt hb⟩
    else ⟨0,Nat.mul_pos hb size⟩
  have pigeon : Fintype.card (Fin P → Fin (B*P)) < Fintype.card (Fin ((B*P)^P+1)) := by
    simp
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f pigeon
  obtain ⟨r,s,lt,same⟩ : ∃ r s, r < s ∧ f r = f s := by
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨i,j,h,eq⟩
    · exact ⟨j,i,h,eq.symm⟩
  have l : r.val < s.val := lt
  refine ⟨s.val-r.val,by omega,by omega,?_⟩
  intro p hp ltP
  have hh := congrArg Fin.val (congrFun same ⟨p,ltP⟩)
  simp only [f,dif_pos hp] at hh
  exact ratio base hp l hh

#print axioms synchronize
end Gap287.G28
