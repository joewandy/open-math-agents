import Hole

/-! The 33-digit control in the open-ended cofactor theorem. This
example is below the G24 prefix. It gives no new range of maxima. -/
namespace Gap287.G25
open Finset G24.Rigidity G23.RenewRow

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def rowPrime : ℕ := 5366341359385390939544794227949
def extraPrime : ℕ := 8317829107047355956294431053321
def fullD : ℕ := 410555180440430163438262940577600
def fullG : ℕ := 203079283326684719
def extraD : ℕ := 442720643463713815200
def auxSet : Finset ℕ := {37,41,43,47,53,59,61,67,71,73}
def chosen : Finset ℕ := {24,25,26,27,28,29,30,32,33,34,35,37,38,40,41,42,43,44,46,47,48,49,52,53,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,73}

theorem prime_row : rowPrime.Prime :=
  Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨7,3,[2,3]⟩,⟨5,2,[2,2]⟩,⟨151,6,[2,3,5,5]⟩,⟨2417,3,[2,2,2,2,151]⟩,⟨19,2,[2,3,3]⟩,⟨229,6,[2,2,3,19]⟩,⟨271,6,[2,3,3,3,5]⟩,⟨251,6,[2,5,5,5]⟩,⟨13,2,[2,2,3]⟩,⟨677,2,[2,2,13,13]⟩,⟨11,2,[2,5]⟩,⟨17,3,[2,2,2,2]⟩,⟨646273,7,[2,2,2,2,2,2,2,3,3,3,11,17]⟩,⟨19388191,7,[2,3,5,646273]⟩,⟨2992683609997,2,[2,2,3,19,677,19388191]⟩,⟨2028141682494966901,10,[2,2,3,3,3,5,5,251,2992683609997]⟩,⟨26431533381530581690923391,7,[2,3,5,7,229,271,2028141682494966901]⟩,⟨5366341359385390939544794227949,2,[2,2,3,7,2417,26431533381530581690923391]⟩]) (by decide +kernel)

theorem prime_extra : extraPrime.Prime :=
  Jump.proves_prime (rs := [⟨3,2,[2]⟩,⟨5,2,[2,2]⟩,⟨7,3,[2,3]⟩,⟨29,2,[2,2,7]⟩,⟨233,3,[2,2,2,29]⟩,⟨467,2,[2,233]⟩,⟨823789,10,[2,2,3,3,7,7,467]⟩,⟨17,3,[2,2,2,2]⟩,⟨11,2,[2,5]⟩,⟨7019,2,[2,11,11,29]⟩,⟨13,2,[2,2,3]⟩,⟨79,3,[2,3,13]⟩,⟨317,2,[2,2,79]⟩,⟨409,21,[2,2,2,3,17]⟩,⟨1321,13,[2,2,2,3,5,11]⟩,⟨417437,2,[2,2,79,1321]⟩,⟨3414634661,3,[2,2,5,409,417437]⟩,⟨266341503559,6,[2,3,13,3414634661]⟩,⟨1013163079538437,6,[2,2,3,317,266341503559]⟩,⟨28047328688425461011033,3,[2,2,2,17,29,7019,1013163079538437]⟩,⟨8317829107047355956294431053321,7,[2,2,2,3,3,5,823789,28047328688425461011033]⟩]) (by decide +kernel)

theorem control_test : Test 73 fullD fullG 372 auxSet := by
  refine ⟨⟨by decide +kernel,check_sound (by decide +kernel)⟩,?_,?_,by decide +kernel⟩
  · decide +kernel
  · decide +kernel

theorem control_base : Base 73 fullD fullG 372 rowPrime :=
  ⟨prime_row,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem control_row : Legal 73 fullD rowPrime chosen := by
  refine ⟨?_,⟨73,by decide +kernel⟩,⟨71,by decide +kernel⟩⟩
  decide +kernel

theorem hole_left : Omitted (74*rowPrime-1) (rowPrime*31) := by
  exact forced_hole control_test control_base (by decide +kernel) (by decide +kernel)
    control_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem hole_right : Omitted (74*rowPrime-1) (rowPrime*31+1) := by
  have c : Cap 47 extraD := ⟨by decide +kernel,check_sound (by decide +kernel)⟩
  exact omitted_pow c prime_extra (by decide : 0 < 1) (by decide +kernel)
    (by decide +kernel) ⟨20,by decide +kernel⟩

theorem control_gap : Jump.Range (rowPrime*31) (74*rowPrime-1) :=
  omitted_range (by decide +kernel) hole_left hole_right

#print axioms prime_row
#print axioms prime_extra
#print axioms control_test
#print axioms control_base
#print axioms control_row
#print axioms hole_left
#print axioms hole_right
#print axioms control_gap
end Gap287.G25
