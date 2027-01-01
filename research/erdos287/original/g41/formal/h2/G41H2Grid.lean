import G41RowMass
import G41Block
import Mathlib.Data.Nat.Log

/-! The blocks need only start at a grid of 64 points per dyadic
interval. Each block excludes every candidate up to the next start. -/
noncomputable section
namespace Gap287.G41.Receipt
open Finset
set_option maxHeartbeats 3000000

variable {M A B : ℕ}

theorem blockExcludes (pair : Block M) (l : M ≤ B) (u : 64*B ≤ 65*M)
    (a : 2 ≤ A) (mass : Mass A B) : ¬ Candidate A B := by
  obtain ⟨z,p,q,lo,up,d,e,good⟩ := pair
  obtain ⟨hp,hq⟩ := good B l (by omega)
  exact obstruction a mass (by omega : 1000*B ≤ 2718*z) (up.trans l) hp hq d e

def Grid (M : ℕ) := ∃ h d : ℕ, 64 ≤ d ∧ d < 128 ∧ M = d*2^h

private lemma align (n B : ℕ) (l : 6 ≤ n) (lo : 2^n ≤ B) (hi : B < 2^(n+1)) :
    ∃ M, Grid M ∧ 2^n ≤ M ∧ M ≤ B ∧ 64*B ≤ 65*M := by
  let q := 2^(n-6)
  let d := B/q
  have hq : 0 < q := pow_pos (by decide) _
  have eq : 2^n = 64*q := by
    calc
      _ = 2^(6+(n-6)) := congrArg (fun x : ℕ => (2:ℕ)^x) (by omega)
      _ = _ := by rw [pow_add]; rfl
  rw [pow_succ, eq] at hi
  rw [eq]
  rw [eq] at lo
  have dl : 64 ≤ d := (Nat.le_div_iff_mul_le hq).2 lo
  have du : d < 128 := (Nat.div_lt_iff_lt_mul hq).2 (by omega)
  have a : 64*q ≤ d*q := Nat.mul_le_mul_right q dl
  have b : d*q ≤ B := Nat.div_mul_le_self _ _
  have c : B < (d+1)*q := (Nat.div_lt_iff_lt_mul hq).1 (Nat.lt_succ_self d)
  rw [Nat.add_mul,Nat.one_mul] at c
  exact ⟨d*q,⟨n-6,d,dl,du,rfl⟩,a,b,by omega⟩

private lemma roundDown {r : ℕ} (hr : 6 ≤ r) (h : 2^r ≤ B) :
    ∃ M, Grid M ∧ 2^r ≤ M ∧ M ≤ B ∧ 64*B ≤ 65*M := by
  have hB : B ≠ 0 := (lt_of_lt_of_le (pow_pos (by decide) r) h).ne'
  have l := Nat.le_log_of_pow_le (by decide : 1 < 2) h
  obtain ⟨M,g,lo,hi,cap⟩ :=
    align _ _ (hr.trans l) (Nat.pow_log_le_self 2 hB)
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) B)
  exact ⟨M,g,(Nat.pow_le_pow_right (by decide) l).trans lo,hi,cap⟩

private lemma roundTower (r : ℕ) (hr : 3 ≤ r) (big : Family.threshold r ≤ B) :
    ∃ M, Grid M ∧ Family.threshold r ≤ M ∧ M ≤ B ∧ 64*B ≤ 65*M :=
  roundDown (r := 2^r)
    ((by decide : 6 ≤ 2^3).trans (Nat.pow_le_pow_right (by decide) hr)) big

theorem grid (big : cut ≤ B) :
    ∃ M, Grid M ∧ cut ≤ M ∧ M ≤ B ∧ 64*B ≤ 65*M :=
  roundTower (Family.exponent 4083 4079) (by decide +kernel) big

def Sampled (P : ℕ → Prop) := ∀ M, Grid M → cut ≤ M → M < originalTop → P M

theorem extend (blocks : Sampled Block) (big : cut ≤ B) (hi : B < originalTop)
    (a : 2 ≤ A) (mass : Mass A B) : ¬ Candidate A B := by
  obtain ⟨M,g,l,u,c⟩ := grid big
  exact blockExcludes (blocks M g l (u.trans_lt hi)) u c a mass

theorem reduce (blocks : Sampled Block) :
    OMA.R_Erdos287_erdos_287_R1_H2_R3_H3_R2_H2_R1.H2 ↔ Below cut := by
  rw [exactTarget]
  constructor
  · exact fun h A B a ab l u => h A B a ab l (u.trans belowTop)
  intro h A B a ab l u mass
  rcases lt_or_ge B cut with small | big
  · exact h A B a ab l small mass
  exact extend blocks big u a mass

#print axioms blockExcludes
#print axioms grid
#print axioms extend
#print axioms reduce
end Gap287.G41.Receipt
