import JoinWindows
import G41Day
import G41SloanRows

/-! A prime-power window is already strong enough for the tests in
receipt 164637. The sharper endpoint requires the full exponential
bound rather than the rounded 2.718 used on the upper side. -/
namespace Gap287.G41.Power
open LocalGap287 Receipt Strip29.Display
open OMA.R_Erdos287_erdos_287_R1_H2_R3_H3_R2_H2_R1
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 50000
set_option maxRecDepth 50000

theorem clearOfPrimes {M q r : ℕ} (big : 137 < q) (hr : 0 < r)
    (hp : q.Prime) (hp' : (2*q^r+1).Prime) (lo : 2*q^r < M)
    (hi : M ≤ 27182818283*q^r/5000000000) : Strip29.Clear M := by
  intro A S c
  have p : 0 < q^r := pow_pos hp.pos r
  have cap : 5000000000*M ≤ 27182818283*q^r := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 5000000000)).mp hi
  have forced : (M:ℝ) < ↑(2*q^r:ℕ) * Real.exp 1 := by
    have t : 5000000000*(M:ℝ) ≤ 27182818283*↑(q^r:ℕ) := by exact_mod_cast cap
    have e := mul_lt_mul_of_pos_left Real.exp_one_gt_d9
      (by exact_mod_cast p : (0:ℝ) < ↑(q^r:ℕ))
    rw [Nat.cast_mul, Nat.cast_ofNat]
    linarith only [t,e]
  rcases c.cross forced lo with x | x
  · exact c.five hp big hr (by omega) (dvd_mul_left _ _) x
  · have b : 137 < 2*q^r+1 := by
      have u : q ≤ q^r := by simpa using Nat.pow_le_pow_right hp.pos hr
      omega
    exact c.five hp' b (r := 1) (by decide) (by rw [pow_one]; omega)
      (by rw [pow_one]) x

theorem segment (w : Window bottom Z) {B : ℕ} (lo : bottom < B) (hi : B ≤ Z) :
    Strip29.Clear B := by
  obtain ⟨_,_,b,f,p,h,l,u⟩ := w B lo hi
  exact clearOfPrimes b f p h l u

theorem stripBelow (T : ℕ) : Below T ↔ Strip29.Strip bottom T := by
  constructor
  · intro h M lo hi A S c
    exact h A M c.left c.range lo hi c.mass ⟨S,c.sub,c.hit,c.keep,c.test⟩
  rintro h A M a b lo hi m ⟨S,s,t,v,r⟩
  exact h M lo hi A S ⟨a,b,m,s,t,v,r⟩

theorem lower {u T : ℕ} (w : Window bottom Z) (b : bottom ≤ u) (z : u ≤ Z) :
    Strip29.Strip u T ↔ Strip29.Strip Z T := by
  refine ⟨fun h M lo hi => h M (z.trans_lt lo) hi, ?_⟩
  intro h M lo hi
  rcases le_or_gt M Z with small | large
  · exact segment w (b.trans_lt lo) small
  exact h _ large hi

theorem receipt (w : Window bottom Z) : H2 ↔ Strip29.Strip Z originalTop :=
  (exactTarget.trans (stripBelow _)).trans
    (lower w le_rfl (lowerOrder.1.trans lowerOrder.2.1).le)

theorem combine {T : ℕ} (w : Window bottom Z) (h : H2 ↔ Below T) :
    H2 ↔ Strip29.Strip Z T :=
  (h.trans (stripBelow _)).trans
    (lower w le_rfl (lowerOrder.1.trans lowerOrder.2.1).le)

theorem day {T : ℕ} (w : Window bottom Z) (h : H2 ↔ Strip29.Strip U T) :
    H2 ↔ Strip29.Strip Z T :=
  h.trans (lower w lowerOrder.1.le lowerOrder.2.1.le)

#print axioms clearOfPrimes
#print axioms segment
#print axioms stripBelow
#print axioms lower
#print axioms receipt
#print axioms combine
#print axioms day
end Gap287.G41.Power
