import FiniteBand
import FinitePower

/-!
A dyadic interval from one arithmetic certificate. The external file
supplies small inputs. All arithmetic is recomputed in Lean.
-/
namespace Gap287.G23.FiniteAll
open FiniteBand

def test (h A s c b g w K D : ℕ) : Bool :=
  let p := 1 + A * 2^s
  let q := 1 + (A/b*c) * 2^s
  FinitePower.test p s g && FinitePower.test q s w &&
  decide (K*D < p) && decide (K*D < q) &&
  decide (c*p+1 = b*q ∨ b*q+1 = c*p) &&
  decide (max (c*p) (b*q) ≤ 2^h) &&
  decide (10*(2^(h+1)-1) ≤ 27*min (c*p) (b*q)) &&
  decide (2^(h+1) ≤ p*(K+1)) && decide (2^(h+1) ≤ q*(K+1))

theorem piece {h K D : ℕ} (cap : RenewRow.Cap K D) (A s c b g w : ℕ)
    (valid : test h A s c b g w K D = true) : Band h (h+1) := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq] at valid
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨one,two⟩,lp⟩,lq⟩,adj⟩,lo⟩,hi⟩,cp⟩,cq⟩ := valid
  exact row cap (FinitePower.prime one) (FinitePower.prime two) lp lq adj lo hi cp cq

#print axioms piece
end Gap287.G23.FiniteAll
