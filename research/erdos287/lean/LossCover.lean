import LossScale

/-!
Every lost denominator has either a prime factor above T or a prime
power p^(log_p(T)+1) above T with p at most sqrt(N). Counting all
multiples is an upper bound even if the two classes overlap.
-/

noncomputable section
namespace Gap287.G23.DivisorLoss

open Finset Real
open scoped Classical


def lost (N T : ℕ) := (Icc 1 N).filter (fun n => ¬ n ∣ Nat.lcmUpto T)

def multiples (N d : ℕ) := (Icc 1 N).filter (fun n => d ∣ n)

def largePrimes (N T : ℕ) := N.primesLE \ T.primesLE

def raised (T p : ℕ) := p ^ (Nat.log p T + 1)

def byPrime (N T : ℕ) := (largePrimes N T).biUnion (multiples N)

def byPower (N T : ℕ) := N.sqrt.primesLE.biUnion (fun p => multiples N (raised T p))

variable {N T n p : ℕ}

theorem count_multiples (N d : ℕ) : #(multiples N d) ≤ N/d := by
  rw [← Nat.card_multiples]
  apply card_le_card_of_injOn (fun i => i-1)
  · intro i hi
    obtain ⟨h,dv⟩ := mem_filter.mp hi
    obtain ⟨lo,up⟩ := mem_Icc.mp h
    refine mem_filter.mpr ⟨mem_range.mpr (by dsimp; omega),?_⟩
    simpa only [Nat.sub_add_cancel lo] using dv
  · intro i hi j hj eq
    have hp := (mem_Icc.mp (mem_filter.mp hi).1).1
    have hq := (mem_Icc.mp (mem_filter.mp hj).1).1
    dsimp at eq
    omega

theorem mem_large (h : p ∈ largePrimes N T) : Nat.Prime p ∧ T < p ∧ p ≤ N := by
  obtain ⟨up,no⟩ := mem_sdiff.mp h
  obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp up
  exact ⟨pr,lt_of_not_ge (fun bad => no (Nat.mem_primesLE.mpr ⟨bad,pr⟩)),le⟩

theorem raised_gt (pr : Nat.Prime p) (T : ℕ) : T < raised T p :=
  Nat.lt_pow_succ_log_self pr.one_lt T

theorem lost_factor (h : n ∈ lost N T) : ∃ p, Nat.Prime p ∧ raised T p ∣ n := by
  obtain ⟨inside,no⟩ := mem_filter.mp h
  have pos : 0 < n := (mem_Icc.mp inside).1
  rw [← Nat.factorization_prime_le_iff_dvd pos.ne' (Nat.lcmUpto_ne_zero _)] at no
  push Not at no
  obtain ⟨p,pr,lt⟩ := no
  rw [Nat.factorization_lcmUpto T pr] at lt
  exact ⟨p,pr,(pr.pow_dvd_iff_le_factorization pos.ne').mpr lt⟩

theorem lost_cover (N T : ℕ) : lost N T ⊆ byPrime N T ∪ byPower N T := by
  intro n hn
  have inside := (mem_filter.mp hn).1
  obtain ⟨pos,le⟩ := mem_Icc.mp inside
  obtain ⟨p,pr,dv⟩ := lost_factor hn
  have lim := (Nat.le_of_dvd pos dv).trans le
  rcases lt_or_ge T p with hi | lo
  · have pd : p ∣ n := (dvd_pow_self p (Nat.succ_ne_zero (Nat.log p T))).trans dv
    have up := (Nat.le_of_dvd pos pd).trans le
    have h : p ∈ largePrimes N T := mem_sdiff.mpr
      ⟨Nat.mem_primesLE.mpr ⟨up,pr⟩,fun g => hi.not_ge (Nat.mem_primesLE.mp g).1⟩
    exact mem_union_left _ (mem_biUnion.mpr ⟨p,h,mem_filter.mpr ⟨inside,pd⟩⟩)
  · have ht := Nat.log_pos pr.one_lt lo
    have sq : p^2 ≤ raised T p := Nat.pow_le_pow_right pr.pos (by omega : 2 ≤ Nat.log p T+1)
    have root : p ≤ N.sqrt := Nat.le_sqrt.mpr (by rw [← pow_two]; exact sq.trans lim)
    have h := Nat.mem_primesLE.mpr ⟨root,pr⟩
    exact mem_union_right _ (mem_biUnion.mpr ⟨p,h,mem_filter.mpr ⟨inside,dv⟩⟩)

#print axioms count_multiples
#print axioms mem_large
#print axioms raised_gt
#print axioms lost_factor
#print axioms lost_cover
end Gap287.G23.DivisorLoss
end
