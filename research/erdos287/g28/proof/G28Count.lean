import G28Rows

/-! Complete survey by block. The checker first asks if the high sites
survive. A missing endpoint can never count as a loss. -/
namespace Gap287.G28
open Finset G27
open scoped Classical

def fastPrime (p : ℕ) : Bool :=
  decide (2 ≤ p) && (Nat.gcd p (min 256 (p-1)).factorial == 1)

private theorem prime_iff {p : ℕ} (hi : p ≤ 65536) : fastPrime p = true ↔ p.Prime := by
  simp only [fastPrime,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  constructor
  · rintro ⟨lo,h⟩
    have large := (Nat.coprime_factorial_iff (show p ≠ 1 by omega)).mp h
    by_contra np
    have sq := Nat.minFac_sq_le_self (show 0 < p by omega) np
    have small : p.minFac ≤ 256 := by
      by_contra! no
      have tmp := Nat.pow_le_pow_left no 2
      exact (by decide : ¬ (257:ℕ)^2 ≤ 65536) (tmp.trans (sq.trans hi))
    have self := Nat.minFac_le (show 0 < p by omega)
    exact np (Nat.prime_def_minFac.mpr ⟨lo,by omega⟩)
  · intro prime
    exact ⟨prime.two_le,(prime.coprime_factorial_of_lt (by have := prime.two_le; omega)).gcd_eq_one⟩

def indicator (p K : ℕ) : ℕ :=
  if K < p then
    if rowExcluded p K.factorial (cutoff K+1) K K then
      if rowExcluded p K.factorial 1 K K then 0 else 1
    else 0
  else 0

def successes (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => successes p i + indicator p (16+i)

def amount (p : ℕ) : ℕ := if fastPrime p then successes p 9 else 0

def batch (off : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | n+1 =>
    let a := amount (off+n+1)
    let old := batch off n
    (old.1+a, old.2 + if a=0 then 0 else 1)

noncomputable def labels (p : ℕ) : Finset ℕ :=
  (Icc 16 24).filter (fun K => RowLoss K p)

private theorem count_at {p : ℕ} (hi : p ≤ 65536) :
    amount p = #(labels p) := by
  rw [labels, card_filter]
  unfold amount
  split
  · rename_i ok
    have hp := (prime_iff hi).mp ok
    have cnt (i : ℕ) :
        successes p i = ∑ K ∈ Ico 16 (16+i), if RowLoss K p then 1 else 0 := by
      induction i with
      | zero => simp [successes]
      | succ i ih =>
        rw [successes,← Nat.add_assoc,sum_Ico_succ_top (by omega),ih]
        congr 1
        have eq : RowLoss (16+i) p ↔ 16+i < p ∧ test (16+i) p = true :=
          ⟨fun h => ⟨h.cut,h.passed⟩,fun h => ⟨by omega,h.1,hp,h.2⟩⟩
        simp only [indicator,eq,test]
        split <;> simp_all only [Bool.and_eq_true,true_and,false_and,if_false]
        all_goals split_ifs <;> simp_all
    have ends : Icc (16:ℕ) 24 = Ico 16 (16+9) := by decide +kernel
    rw [ends,cnt]
  · rename_i no
    have np := mt (prime_iff hi).mpr no
    exact (sum_eq_zero fun K _ => if_neg fun h : RowLoss K p => np h.prime).symm

theorem count_eq (n : ℕ) (hi : n ≤ 65536) :
    batch 0 n = (∑ p ∈ Icc 1 n, #(labels p),
                 #((Icc 1 n).filter (fun p => (labels p).Nonempty))) := by
  rw [card_filter]
  have ii : Icc 1 n = Ico 1 (n+1) := by ext; simp
  rw [ii]
  clear ii
  induction n with
  | zero => simp [batch]
  | succ n ih =>
    rw [batch,ih (by omega),zero_add,sum_Ico_succ_top (by omega : 1 ≤ n+1),
      sum_Ico_succ_top (by omega : 1 ≤ n+1),count_at hi]
    simp only [Prod.mk.injEq,true_and]
    by_cases h : (labels (n+1)).Nonempty
    · simp [h,card_ne_zero.mpr h]
    · have he := not_nonempty_iff_eq_empty.mp h
      simp [he]

theorem extend {off n k a b c d : ℕ} (h : batch off n = (a,b))
    (g : batch (off+n) k = (c,d)) : batch off (n+k) = (a+c,b+d) := by
  have add (i : ℕ) :
      batch off (n+i) = (a + (batch (off+n) i).1,b + (batch (off+n) i).2) := by
    induction i with
    | zero => simp [batch,h]
    | succ i ih =>
      rw [← Nat.add_assoc,batch,ih]
      simp only [batch,Nat.add_assoc]
  rw [add,g]

#print axioms count_eq
#print axioms extend
end Gap287.G28
