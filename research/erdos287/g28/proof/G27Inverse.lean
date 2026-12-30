import G27Projection
import G27Local
import G27Fill
import G27Carry
import G27Size
import Mathlib.Data.Nat.Sqrt

/-!
Exact projections for simultaneous choices on short prime-power rows.
The list here has no requirement on consecutive gaps.
-/
namespace Gap287.G27
open Finset

def shortRows (M : ℕ) (R : Finset ℕ) : Prop :=
  ∀ q ∈ R, M < (2^20+1)*q ∧ ∃ p i : ℕ, p.Prime ∧ 0 < i ∧ q = p^i

set_option exponentiation.threshold 18000 in
theorem shortRoot {M : ℕ} (big : 2^17000 ≤ M) : 2^20+1 ≤ M.sqrt := by
  apply Nat.le_sqrt'.mpr
  exact le_trans (show (2^20+1 : ℕ)^2 ≤ 2^42 by decide)
    ((Nat.pow_le_pow_right (by decide) (by decide : 42 ≤ 17000)).trans big)

theorem shortLarge {M : ℕ} {R : Finset ℕ}
    (big : 2^17000 ≤ M) (rows : shortRows M R) : largeRows M.sqrt R := by
  intro q hq
  obtain ⟨cut, form⟩ := rows q hq
  refine ⟨lt_of_not_ge (fun le => cut.not_ge ?_),form⟩
  exact (Nat.mul_le_mul (shortRoot big) le).trans (Nat.sqrt_le M)

theorem projectWithRoom {M B : ℕ} {R F : Finset ℕ}
    (hb : 6 ≤ B) (lo : B^2 ≤ M) (hi : M < (B+1)^2)
    (rows : largeRows B R) (sites : patternOn M R F)
    (room : rs F + 4 * (Nat.primeCounting B:ℚ)/B ≤ 1/2) :
    (∃ S, realizes M R F S) ↔ cancels R F := by
  constructor
  · rintro ⟨S,h⟩
    exact necessaryRows rows sites h
  intro ok
  have extended : onGridOrRow B M R F :=
    fun n hn => ⟨(sites n hn).1,(sites n hn).2.1,.inl (sites n hn).2.2⟩
  obtain ⟨S,h,_⟩ := extendPattern (fun _ => carryGrid hb hi) (fun _ => fillGrid hb)
    hb lo hi rows extended room ok
  exact ⟨S,h⟩

theorem shortProjection {M : ℕ} {R F : Finset ℕ}
    (big : 2^17000 ≤ M) (rows : shortRows M R) (sites : patternOn M R F) :
    (∃ S, realizes M R F S) ↔ cancels R F := by
  have hb : 6 ≤ M.sqrt := le_trans (by decide) (shortRoot big)
  apply projectWithRoom hb (Nat.sqrt_le' M) (Nat.lt_succ_sqrt' M) (shortLarge big rows) sites
  refine (shortSize big (Nat.sqrt_le' M) (Nat.lt_succ_sqrt' M) ?_).le
  intro n hn
  obtain ⟨a,b,q,hq,hd⟩ := sites n hn
  obtain ⟨cut,p,i,hp,hi,rfl⟩ := rows q hq
  exact ⟨a,b,p,i,hp,hi,hd,cut⟩

/-- Every test can be evaluated directly on that one row. This includes
nested powers at a common prime, with the same membership at shared sites. -/
theorem rowwise {B : ℕ} {R F : Finset ℕ} (rows : largeRows B R) :
    cancels R F ↔ ∀ q ∈ R, ¬ q ∣ (rs (F.filter (fun n => q ∣ n))).den := by
  apply forall_congr'
  intro q
  apply forall_congr'
  intro hq
  obtain ⟨p,i,hp,_,rfl⟩ := (rows q hq).2
  exact powerRowLocal hp F

#print axioms shortRoot
#print axioms shortLarge
#print axioms projectWithRoom
#print axioms shortProjection
#print axioms rowwise
end Gap287.G27
