import Complement
import PrimePower
import LocalRange

/-!
Uniform application of the cofactor certificate. The step is parameterised
by the base, index and small modular relation. Each call checks both sites.
-/

namespace Gap287.G24
open Finset G23 G23.RenewRow

/-- Every smaller maximum may use its own local multiplier. -/
def Blocked (B z : ℕ) : Prop := ∀ M, M ≤ B → LocalPower.Excluded M z

theorem blocked {K D E P C u v p g B z : ℕ}
    (c : Cap K D) (mid : Cap (K/2) E) (eq : D = P*E) (sum : whole D K = C)
    (pp : 0 < P) (small : P < p) (vp : 0 < v) (res : P ∣ u*C+v*p)
    (size : C/p*(C/p*u+v) < P)
    (hp : p.Prime) (hg : 0 < g) (upper : B < (K+1)*p^g) (div : p^g ∣ z) :
    Blocked B z := by
  intro M hi
  have clear : ∀ j ∈ Icc 1 K, j ∣ D :=
    fun j hj => c.clears _ (mem_Icc.mp hj).1 (mem_Icc.mp hj).2
  apply LocalPower.top_of_subsets hp hg (hi.trans_lt upper) div clear
  intro J sub some legal
  have cop := (hp.coprime_iff_not_dvd.mpr
    (show ¬ p ∣ P from fun h => small.not_ge (Nat.le_of_dvd pp h))).symm
  have zero := only_zero c mid eq sum cop hp.pos vp res size sub legal
  obtain ⟨n,hn⟩ := some
  have pos : 0 < D/n := Nat.div_pos (Nat.le_of_dvd c.pos (clear _ (sub hn)))
    (mem_Icc.mp (sub hn)).1
  exact (pos.trans_le (single_le_sum (f := fun j => D/j)
    (fun _ _ => Nat.zero_le _) hn)).ne' zero

theorem pair {B L z : ℕ} (a : Blocked B z) (b : Blocked B (z+1))
    (pos : 0 < z) (lo : z+1 ≤ L) (hi : B ≤ 2718*z/1000) :
    LocalRange.Range L B := by
  intro M low high
  have right := lo.trans low
  refine ⟨z, right, LocalRange.harmonic pos (by omega) (high.trans hi), ?_⟩
  intro y hy
  rcases hy with rfl | rfl
  · exact a M high
  · exact b M high

def target (i : ℕ) : ℕ := 5^(i+1)*2^(16968-i)

def D37 : ℕ := 5342931457063200
def E37 : ℕ := 12252240
def P37 : ℕ := 436077930
def C37 : ℕ := 22448787204820163

def stepTest (i p u v : ℕ) : Bool :=
  let z := 14*p^367
  let m := target (i+1)
  decide (0 < v) && decide (P37 < p) && decide (P37 ∣ u*C37+v*p) &&
  decide (C37/p*(C37/p*u+v) < P37) &&
  decide (z+1 ≤ target i) && decide (m ≤ 2718*z/1000) &&
  decide (m < 38*p^367) && decide (m < 3*(z+1)) && decide (4 < z+1)

theorem step {i p u v : ℕ} (hp : p.Prime)
    (hq : checkPrime (14*p^367+1) p 367 16384 = true)
    (hs : stepTest i p u v = true) :
    LocalRange.Range (target i) (target (i+1)) := by
  simp only [stepTest, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨vp, small⟩, res⟩, size⟩, low⟩, high⟩, left⟩, right⟩, big⟩ := hs
  have cap : Cap 37 D37 := ⟨by decide, check_sound (by decide +kernel)⟩
  have mid : Cap (37/2) E37 := ⟨by decide, check_sound (by decide +kernel)⟩
  have two : Cap 2 2 := ⟨by decide, check_sound (by decide)⟩
  have a : Blocked (target (i+1)) (14*p^367) :=
    blocked cap mid (by decide) (by decide +kernel) (by decide) small vp res size hp
      (g := 367) (by decide) left (dvd_mul_left _ _)
  have b : Blocked (target (i+1)) (14*p^367+1) := by
    intro M hi
    apply LocalPower.top two (checkedPrime hp hq) (g := 1) (by decide) big
    · rw [pow_one]
      exact hi.trans_lt right
    · rw [pow_one]
  exact pair a b (by omega) low high

#print axioms blocked
#print axioms pair
#print axioms step
end Gap287.G24
