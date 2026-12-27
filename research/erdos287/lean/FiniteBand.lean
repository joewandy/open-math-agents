import RenewCap

/-! Row certificates for the finite dyadic subproblem in
sloan/finite/Reduction.lean. Good is the statement from
sloan/finite/Prefix.lean, in an independent namespace. -/
namespace Gap287.G23.FiniteBand
open Finset

def Good (B : ℕ) : Prop :=
  ∃ x : ℕ, x + 1 ≤ B ∧ 10 * B ≤ 27 * x ∧
    ∀ y : ℕ, (y = x ∨ y = x + 1) →
      ∃ p K D : ℕ, Nat.Prime p ∧ p ∣ y ∧ B < p * (K + 1) ∧
        0 < D ∧ (∀ j ∈ Finset.Icc 1 K, j ∣ D) ∧
        (∑ j ∈ Finset.Icc 1 K, D / j) < p

def Band (h j : ℕ) : Prop := ∀ B : ℕ, 2^h ≤ B → B < 2^j → Good B

theorem join {h i j : ℕ} (left : Band h i) (right : Band i j) : Band h j := by
  intro B lo hi
  exact (lt_or_ge B (2^i)).elim (left B lo) (fun hB => right B hB hi)

theorem pred_lower {h j : ℕ} (band : Band h j) :
    ∀ B : ℕ, 2^h-1 < B → B < 2^j → Good B :=
  fun B lo hi => band B (by omega) hi

theorem sum_le (K D : ℕ) : (∑ j ∈ Icc 1 K, D/j) ≤ K*D := by
  calc
    _ ≤ ∑ _ ∈ Icc 1 K, D := sum_le_sum (fun _ _ => Nat.div_le_self _ _)
    _ = K*D := by rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,smul_eq_mul]

theorem goodXY {B c b p q K D : ℕ} (cap : RenewRow.Cap K D)
    (hp : p.Prime) (hq : q.Prime) (lp : K*D < p) (lq : K*D < q)
    (adj : c*p + 1 = b*q ∨ b*q + 1 = c*p)
    (lo : max (c*p) (b*q) ≤ B) (hi : 10*B ≤ 27*min (c*p) (b*q))
    (cp : B < p*(K+1)) (cq : B < q*(K+1)) : Good B := by
  have clear : ∀ j ∈ Icc 1 K, j ∣ D := fun j hj =>
    cap.clears j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2
  have bound := sum_le K D
  refine ⟨min (c*p) (b*q),by omega,hi,?_⟩
  intro y hy
  have sides : y = c*p ∨ y = b*q := by omega
  rcases sides with rfl|rfl
  · exact ⟨p,K,D,hp,dvd_mul_left p c,cp,cap.pos,clear,bound.trans_lt lp⟩
  · exact ⟨q,K,D,hq,dvd_mul_left q b,cq,cap.pos,clear,bound.trans_lt lq⟩

theorem interval {h j c b p q K D : ℕ} (cap : RenewRow.Cap K D)
    (hp : p.Prime) (hq : q.Prime) (lp : K*D < p) (lq : K*D < q)
    (adj : c*p + 1 = b*q ∨ b*q + 1 = c*p)
    (lo : max (c*p) (b*q) ≤ 2^h) (hi : 10*(2^j-1) ≤ 27*min (c*p) (b*q))
    (cp : 2^j ≤ p*(K+1)) (cq : 2^j ≤ q*(K+1)) : Band h j := by
  intro B lower upper
  exact goodXY cap hp hq lp lq adj (lo.trans lower)
    ((Nat.mul_le_mul_left 10 (by omega : B ≤ 2^j-1)).trans hi)
    (upper.trans_le cp) (upper.trans_le cq)

theorem row {h c b p q K D : ℕ} (cap : RenewRow.Cap K D)
    (hp : p.Prime) (hq : q.Prime) (lp : K*D < p) (lq : K*D < q)
    (adj : c*p + 1 = b*q ∨ b*q + 1 = c*p)
    (lo : max (c*p) (b*q) ≤ 2^h) (hi : 10*(2^(h+1)-1) ≤ 27*min (c*p) (b*q))
    (cp : 2^(h+1) ≤ p*(K+1)) (cq : 2^(h+1) ≤ q*(K+1)) : Band h (h+1) :=
  interval cap hp hq lp lq adj lo hi cp cq

#print axioms join
#print axioms pred_lower
#print axioms sum_le
#print axioms goodXY
#print axioms interval
#print axioms row
end Gap287.G23.FiniteBand
