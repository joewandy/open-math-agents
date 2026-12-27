import OMAReductions.R_Erdos287_erdos_287_R1_H2_R3_H2_R1
import CubicPrime
import FiniteBand

/-! A prime pair for the last finite interval. A common denominator
through 4600 suffices on both sides, so no projection primes are needed. -/

namespace Gap287.G23.FiniteEnd

open Finset

set_option exponentiation.threshold 22000

/-- The coefficient at offset 566 of the progression with step
lcm(1,...,2800) times 2^7200. Its origin is checked separately in verify.py. -/
def coefficient : ℕ :=
  32814422093093765055495786044700504641147580884457671842993820117212765259236910563557983928625188749183094181252079760402748554326818246419990088192230878954427945417164749589611391874583103842298009931867832762053185566531727895286484073683076121857348272494710330066490689648084312671617315046566950449570801575465012523537909801107244788136175541940996088520994815994267189308822622890903814946572679432480619979841571415330737025975996320280577602289070466395346846149303065091843703002891694746973942798522981166276974586251545360933354504711531105112512592244537981772921364945147300932939756829179739333906660327541888187246629521930766561896270481880482955825729774708024046044006322766593847461066151135752254240463777222151304523745100702749726814870280149656046528966801692326012048507004264338732544926066114651382825075701425409851397606337770233108962134041321362811738766559979761766852293095484095134265427523242299969788556803988804031659694543174177521494077157917814593428909070096267522846042356226042004687411875404056533864307038058499836089981432322654005079987739655214337984052919185074034147355209051563859759767281560542314707508060808814132154916687785607801425909074887772510283544327785666703585262939355690019279052941280541666724161938610563803641156976584724055947788326330750616628748395711862365686714485050090693881005586185600800622835962045029304668692648451604787561686315567644508365491859000412927478523068734838163184775911607963362008266788871789577743282654670251562117188717307735156712361848647472542469271655347801153314628016524578226701025215388812156881382490673679353039821937618634169055681208439520181074319453556345773631351671908774229918652461424196714824759772979526117430515694664617809965304106987804334391600781365934206446018413592041952903608734387389789141742329405297651604611536014241154899297534665383336428190124800000

def p : ℕ := 1 + coefficient * 2^7200
def q : ℕ := 1 + 2566 * ((p-1) / 2565)
def x : ℕ := 2565 * q
def U : ℕ := 1116544 * 2^13475 / 1000000

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem firstPrime : p.Prime :=
  CubicPrime.prime (e := 7200) (a := 2819) (z := 0) (by decide +kernel)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem secondPrime : q.Prime :=
  CubicPrime.prime (e := 7200) (a := 2803) (z := 0) (by decide +kernel)

theorem adjacent : x + 1 = 2566 * p := by decide +kernel

theorem low : x + 1 ≤ 2^13475 := by decide +kernel

theorem high : 1000000 * U ≤ 2718281 * x := by decide +kernel

theorem sizeP : 2^6710 < p := by decide +kernel

theorem sizeQ : 2^6710 < q := by decide +kernel

theorem roomP : U < p * (4600+1) := by decide +kernel

theorem roomQ : U < q * (4600+1) := by decide +kernel

/-- The entire cleared cofactor sum is already below either prime. -/
theorem zero_cap {r : ℕ} (big : 2^6710 < r) :
    (∑ j ∈ Icc 1 4600, RenewRow.denominator / j) / r = 0 :=
  Nat.div_eq_of_lt ((FiniteBand.sum_le _ _).trans_lt (RenewRow.threshold.trans big))

/-- Ordinary cofactor certificates also hold throughout the final interval. -/
theorem span {B : ℕ} (lo : 2^13475 ≤ B) (hi : B ≤ U) : FiniteBand.Good B := by
  have lower : max (2565*q) (2566*p) ≤ 2^13475 := by decide +kernel
  have upper : 10*U ≤ 27*min (2565*q) (2566*p) := by decide +kernel
  exact FiniteBand.goodXY (c := 2565) (b := 2566) RenewRow.cap secondPrime firstPrime
    (RenewRow.threshold.trans sizeQ) (RenewRow.threshold.trans sizeP)
    (Or.inl adjacent) (lower.trans lo) ((Nat.mul_le_mul_left 10 hi).trans upper)
    (hi.trans_lt roomQ) (hi.trans_lt roomP)

/-- The exact H3 of the finite reduction. Both projections are empty,
so the product modulus is one. -/
theorem final : OMA.R_Erdos287_erdos_287_R1_H2_R3_H2_R1.H3 := by
  have clears : ∀ j ∈ Icc 1 4600, j ∣ RenewRow.denominator := fun j hj =>
    RenewRow.cap.clears j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2
  unfold OMA.R_Erdos287_erdos_287_R1_H2_R3_H2_R1.H3
  refine ⟨x, low, high, ?_⟩
  rintro y (hy | hy) <;> subst y
  · refine ⟨q, 4600, RenewRow.denominator, secondPrime, dvd_mul_left q 2565, roomQ,
      RenewRow.cap.pos, clears, ∅, fun _ => 0, by simp, ?_⟩
    simp [zero_cap sizeQ]
  · refine ⟨p, 4600, RenewRow.denominator, firstPrime, ?_, roomP,
      RenewRow.cap.pos, clears, ∅, fun _ => 0, by simp, ?_⟩
    · rw [adjacent]
      exact dvd_mul_left p 2566
    · simp [zero_cap sizeP]

/-- The two earlier intervals remain separate inputs to the finite reduction. -/
theorem to_parent (h₁ : OMA.R_Erdos287_erdos_287_R1_H2_R3_H2_R1.H1)
    (h₂ : OMA.R_Erdos287_erdos_287_R1_H2_R3_H2_R1.H2) :
    OMA.R_Erdos287_erdos_287_R1_H2_R3.H2 :=
  OMA.R_Erdos287_erdos_287_R1_H2_R3_H2_R1.main h₁ h₂ final

#print axioms firstPrime
#print axioms secondPrime
#print axioms adjacent
#print axioms low
#print axioms high
#print axioms sizeP
#print axioms sizeQ
#print axioms roomP
#print axioms roomQ
#print axioms zero_cap
#print axioms span
#print axioms final
#print axioms to_parent

end Gap287.G23.FiniteEnd
