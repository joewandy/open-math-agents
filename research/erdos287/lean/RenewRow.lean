import RenewCross

/-!
Join intervals by ordinary integer adjacency. Each interval may come
from an independently chosen prime, power, sign or cofactor cap.
-/

section
namespace Gap287.G23.RenewRow

open Finset
set_option exponentiation.threshold 10000

theorem chain {n : ℕ} {L H : ℕ → ℕ}
    (ranges : ∀ i ≤ n, Jump.Range (L i) (H i))
    (links : ∀ i < n, L (i+1) ≤ H i + 1) : Jump.Range (L 0) (H n) := by
  induction n with
  | zero => exact ranges 0 le_rfl
  | succ n ih =>
    exact Jump.Range.join
      (ih (fun i le => ranges i (le.trans (Nat.le_succ _)))
        (fun i lt => links i (lt.trans (Nat.lt_succ_self _))))
      (ranges _ le_rfl) (links _ (Nat.lt_succ_self _))

theorem chain_fin {n : ℕ} (L H : Fin (n+1) → ℕ)
    (ranges : ∀ i, Jump.Range (L i) (H i))
    (links : ∀ i : Fin n, L i.succ ≤ H i.castSucc + 1) :
    Jump.Range (L 0) (H (Fin.last n)) := by
  induction n with
  | zero => exact ranges 0
  | succ n ih =>
    have prefixRange := ih (fun i => L i.castSucc) (fun i => H i.castSucc)
      (fun i => ranges i.castSucc) (fun i => links i.castSucc)
    exact Jump.Range.join prefixRange (ranges (Fin.last (n+1))) (links (Fin.last n))

theorem chain_trans {ι : Type*} {i j : ι} (L H : ι → ℕ)
    (ranges : ∀ t, Jump.Range (L t) (H t))
    (path : Relation.ReflTransGen (fun x y => L y ≤ H x + 1) i j) :
    Jump.Range (L i) (H j) := by
  induction path with
  | refl => exact ranges _
  | tail _ link ih => exact Jump.Range.join ih (ranges _) link

/-- A record of the six natural numbers, independent of how their
arithmetic hypotheses are verified. -/
structure Witness where
  z : ℕ
  p : ℕ
  q : ℕ
  g : ℕ
  a : ℕ
  b : ℕ

structure Witness.Valid (w : Witness) : Prop where
  hp : w.p.Prime
  hq : w.q.Prime
  hg : 0 < w.g
  lp : 2^6710 < w.p
  lq : 2^6710 < w.q
  pair : (w.a*w.p^w.g = w.z ∧ w.b*w.q = w.z+1) ∨
    (w.a*w.p^w.g = w.z+1 ∧ w.b*w.q = w.z)

/-- Both cofactor bounds are strict. The harmonic bound is inclusive. -/
def Witness.top (w : Witness) : ℕ :=
  min (2718*(w.z+1)/1000) (min (4601*w.p^w.g-1) (4601*w.q-1))

theorem Witness.range {w : Witness} (v : w.Valid) : Jump.Range w.z w.top := by
  have h : w.top ≤ min (4601*w.p^w.g-1) (4601*w.q-1) := min_le_right _ _
  obtain ⟨pCap,qCap⟩ := le_min_iff.mp h
  have dp : 0 < w.p^w.g := pow_pos v.hp.pos _
  have dq := v.hq.pos
  exact interval_common cap v.hp v.hq v.hg (threshold.trans v.lp) (threshold.trans v.lq)
    v.pair (min_le_left _ _) (by omega) (by omega)

theorem witness_chain {n : ℕ} (w : Fin (n+1) → Witness) (valid : ∀ i, (w i).Valid)
    (links : ∀ i : Fin n, (w i.succ).z ≤ (w i.castSucc).top + 1) :
    Jump.Range (w 0).z (w (Fin.last n)).top :=
  chain_fin (fun i => (w i).z) (fun i => (w i).top) (fun i => Witness.range (valid i)) links

#print axioms chain
#print axioms chain_fin
#print axioms chain_trans
#print axioms Witness.range
#print axioms witness_chain
end Gap287.G23.RenewRow
end
