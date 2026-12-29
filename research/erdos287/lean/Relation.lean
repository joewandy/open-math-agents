import Sites
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Prod

/-!
A relation exists before any reciprocal choices are made. Every one of
these short relations must survive both a sign test and a divisibility
test when the final cofactor is prime. The converse is not asserted.
-/
namespace Gap287.G25
open Finset G24.Rigidity

variable {K D G H p q x R : ℕ} {T S : Finset ℕ}

def Relation (G p q R : ℕ) (u v : ℤ) : Prop :=
  (u ≠ 0 ∨ v ≠ 0) ∧ |u| ≤ (R:ℤ) ∧ |v| ≤ (R:ℤ) ∧ (G:ℤ) ∣ (p:ℤ)*u-(q:ℤ)*v

theorem exists_relation (p q : ℕ) (pos : 0 < G) (room : G < (R+1)^2) :
    ∃ u v : ℤ, Relation G p q R u v := by
  let grid := (range (R+1)) ×ˢ (range (R+1))
  let f : ℕ × ℕ → ℕ := fun z => (p*z.1+q*z.2)%G
  have big : #(range G) < #grid := by
    simpa only [grid,card_product,card_range,pow_two] using room
  have maps : Set.MapsTo f grid (range G) :=
    fun _ _ => mem_range.mpr (Nat.mod_lt _ pos)
  obtain ⟨⟨i,j⟩,h,⟨k,l⟩,t,ne,same⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to big maps
  simp only [grid,mem_product,mem_range] at h t
  have e : p*k+q*l ≡ p*i+q*j [MOD G] := same.symm
  have dv := Nat.modEq_iff_dvd.mp e
  push_cast at dv
  refine ⟨(i:ℤ)-k,(l:ℤ)-j,?_,?_,?_,?_⟩
  · by_contra! bad
    exact ne (Prod.ext (by dsimp;omega) (by dsimp;omega))
  · apply abs_le.mpr;constructor <;> omega
  · apply abs_le.mpr;constructor <;> omega
  · convert dv using 1
    ring

theorem same_sign {A B u v : ℤ} (ha : 0 < A) (hb : 0 < B)
    (e : A*v=B*u) (nz : u ≠ 0 ∨ v ≠ 0) : 0 < u*v := by
  rcases lt_trichotomy u 0 with hu | hu | hu
  · have f : A*v < 0 := e.trans_lt (mul_neg_of_pos_of_neg hb hu)
    exact mul_pos_of_neg_of_neg hu (neg_of_mul_neg_right f ha.le)
  · rw [hu,mul_zero] at e
    exact False.elim ((nz.resolve_left (not_not.mpr hu)) ((mul_eq_zero.mp e).resolve_left ha.ne'))
  · have f : 0 < A*v := (mul_pos hb hu).trans_eq e.symm
    exact mul_pos hu (pos_of_mul_pos_right f ha.le)

theorem every_relation (w : Test K D G H T) (hp : Base K D G H p) (hq : Base K D G H q)
    (unit : mass S = 1) (bounds : ∀ n ∈ S, 0 < n ∧ n ≤ q*K)
    (last : q*K ∈ S) (hk : K.Prime) (simple : ¬K ∣ D/K)
    (order : q < p) (hx : x ∈ S) (dx : p ∣ x)
    (room : H^3*(R+R) < G) {u v : ℤ} (rel : Relation G p q R u v) :
    0 < u*v ∧ K ∣ u.natAbs := by
  have cq : q*K < (K+1)*q := by rw [Nat.succ_mul,mul_comm q]; exact Nat.lt_add_of_pos_right hq.prime.pos
  have cp := cq.trans_le (Nat.mul_le_mul_left _ order.le)
  have f := projection w hp unit bounds cp hx dx
  have s := projection w hq unit bounds cq last (dvd_mul_right _ _)
  obtain ⟨ne,ru,rv,m⟩ := rel
  have small : (H:ℤ)^3*(|u|+|v|) < (G:ℤ) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (add_le_add ru rv) (by positivity : 0 ≤ (H:ℤ)^3))
      (by exact_mod_cast room)
  obtain ⟨a,b,ha,hb,pa,qb,e⟩ := agree w hp hq f s m small
  have top : K < 2*K := by have := hk.pos;omega
  have ka : K ∣ a := by
    by_contra h
    have hit := (bit w.cap.clears hk top le_rfl f.inside simple (upper_unit hp hk le_rfl) pa).mpr h
    have up := (bounds _ ((site hp.prime.pos).mp hit)).2
    exact (Nat.mul_lt_mul_of_pos_right order hk.pos).not_ge up
  have kb : ¬K ∣ b :=
    (bit w.cap.clears hk top le_rfl s.inside simple (upper_unit hq hk le_rfl) qb).mp
      ((site hq.prime.pos).mpr last)
  have absEq := congrArg Int.natAbs e
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at absEq
  have d : K ∣ b*u.natAbs := absEq ▸ dvd_mul_of_dvd_left ka v.natAbs
  exact ⟨same_sign (by exact_mod_cast ha) (by exact_mod_cast hb) e ne,
    (hk.dvd_mul.mp d).resolve_left kb⟩

#print axioms exists_relation
#print axioms same_sign
#print axioms every_relation
end Gap287.G25
