import G40Core
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Choose

open Finset
namespace Gap287.G40
set_option maxHeartbeats 2000000

def denom (Q : ℕ) (S : Finset ℕ) := Q * ∏ p ∈ S, p

/-- The input from preparation is individual inverse-sum coverage. Neither
    joint coverage nor an already corrected numerator is required. -/
structure Reserves (Q : ℕ) (S : Finset ℕ) (V : ℕ → Finset ℕ) : Prop where
  prime : ∀ p ∈ S, p.Prime
  unit : ∀ p ∈ S, ¬p ∣ Q
  place : ∀ p ∈ S, ∀ n ∈ V p, p ∣ n ∧ n / p ∣ Q
  disjoint : (↑S : Set ℕ).PairwiseDisjoint V
  attain : ∀ p ∈ S, ∀ x : ZMod p, ∃ K ⊆ V p, ∑ n ∈ K, ((↑(n / p) : ZMod p)⁻¹) = x

variable {Q p q n : ℕ} {S F : Finset ℕ} {V : ℕ → Finset ℕ}

theorem denomErase (Q : ℕ) (hp : p ∈ S) :
    denom Q (S.erase p) * p = denom Q S := by
  rw [denom, denom, mul_assoc, prod_erase_mul S (fun i => i) hp]

theorem poolDiv (r : Reserves Q S V) (hp : p ∈ S) (hn : n ∈ V p) :
    n ∣ denom Q S := by
  obtain ⟨a,b⟩ := r.place p hp n hn
  have h := Nat.mul_dvd_mul b (dvd_prod_of_mem (fun i => i) hp)
  rw [Nat.div_mul_cancel a] at h
  exact h

/-- All other rows contribute zero at p, including after arbitrary subsetting. -/
theorem poolZero (r : Reserves Q S V) (hp : p ∈ S) (hq : q ∈ S) (ne : p ≠ q)
    (hn : n ∈ V q) : p ∣ denom Q S / n := by
  obtain ⟨a,b⟩ := r.place q hq n hn
  apply (Nat.dvd_div_iff_mul_dvd (poolDiv r hq hn)).mpr
  have h : q * p ∣ ∏ i ∈ S, i := by
    rw [← prod_erase_mul S (fun i => i) hp]
    exact Nat.mul_dvd_mul (dvd_prod_of_mem (fun i => i) (mem_erase.mpr ⟨ne.symm,hq⟩))
      (dvd_refl p)
  have d := Nat.mul_dvd_mul b h
  rw [← mul_assoc, Nat.div_mul_cancel a] at d
  exact d

/-- One row can supply any scaled numerator at its own prime. -/
theorem poolTarget (r : Reserves Q S V) (hp : p ∈ S) (z : ℕ) :
    ∃ K ⊆ V p, code (denom Q S) K ≡ z [MOD p] := by
  let d := denom Q (S.erase p)
  have pp := r.prime p hp
  have un := pp.coprime_iff_not_dvd.mpr (r.unit p hp)
  have ud : IsUnit (d : ZMod p) := by
    apply (ZMod.isUnit_iff_coprime d p).mpr
    apply Nat.Coprime.symm
    apply un.mul_right
    apply pp.coprime_iff_not_dvd.mpr
    apply prodAvoids pp
    intro q hq
    obtain ⟨ne,h⟩ := mem_erase.mp hq
    exact pp.coprime_iff_not_dvd.mp ((Nat.coprime_primes pp (r.prime q h)).mpr ne.symm)
  obtain ⟨K, hK, cover⟩ := r.attain p hp ((d : ZMod p)⁻¹ * z)
  refine ⟨K, hK, (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  rw [code, Nat.cast_sum]
  calc
    _ = (d : ZMod p) * ∑ n ∈ K, ((↑(n / p) : ZMod p)⁻¹) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro n hn
      obtain ⟨a,b⟩ := r.place p hp n (hK hn)
      have uj := (ZMod.isUnit_iff_coprime (n/p) p).mpr (un.of_dvd_right b).symm
      have key : denom Q S / n * (n / p) = d := by
        apply Nat.mul_right_cancel pp.pos
        rw [mul_assoc, Nat.div_mul_cancel a, Nat.div_mul_cancel (poolDiv r hp (hK hn))]
        exact (denomErase Q hp).symm
      have cast : (↑(denom Q S / n) : ZMod p) * ↑(n / p) = d := by
        rw [← Nat.cast_mul, key]
      rw [← cast, mul_assoc, ZMod.mul_inv_of_unit _ uj, mul_one]
    _ = _ := by rw [cover, ← mul_assoc, ZMod.mul_inv_of_unit _ ud, one_mul]

/-- A single set of deletions works for every prime simultaneously. -/
theorem jointTarget (r : Reserves Q S V) (z : ℕ) :
    ∃ K ⊆ S.biUnion V, ∀ p ∈ S, code (denom Q S) K ≡ z [MOD p] := by
  choose! W sub hit using fun p hp => poolTarget r (p := p) hp z
  have disj : (↑S : Set ℕ).PairwiseDisjoint W := by
    intro p hp q hq ne
    exact Disjoint.mono (sub p hp) (sub q hq) (r.disjoint hp hq ne)
  refine ⟨S.biUnion W, ?_, ?_⟩
  · intro n hn
    obtain ⟨p,hp,h⟩ := mem_biUnion.mp hn
    exact mem_biUnion.mpr ⟨p,hp,sub p hp h⟩
  intro p hp
  have zero : p ∣ ∑ q ∈ S.erase p, code (denom Q S) (W q) := by
    apply dvd_sum
    intro q hq
    obtain ⟨ne,h⟩ := mem_erase.mp hq
    exact dvd_sum fun _ hn => poolZero r hp h ne.symm (sub q h hn)
  have split : code (denom Q S) (S.biUnion W) = ∑ q ∈ S, code (denom Q S) (W q) :=
    sum_biUnion disj
  rw [split, ← sum_erase_add S (fun q => code (denom Q S) (W q)) hp]
  simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr zero).add (hit p hp)

/-- Cancelling the product requires integer divisibility, not just a bound on the mass. -/
theorem cancelPools (r : Reserves Q S V) (pos : ∀ n ∈ F, 0 < n)
    (inside : S.biUnion V ⊆ F) (g : grid (denom Q S) F) :
    ∃ K ⊆ S.biUnion V, grid Q (F \ K) := by
  obtain ⟨z,hz⟩ := g
  obtain ⟨K,sub,hit⟩ := jointTarget r z
  have kf : K ⊆ F := sub.trans inside
  have e := congrArg ((denom Q S : ℝ) * ·) (massDiff kf)
  have div (n : ℕ) (hn : n ∈ K) : n ∣ denom Q S := by
    obtain ⟨p,hp,h⟩ := mem_biUnion.mp (sub hn)
    exact poolDiv r hp h
  rw [mul_add, hz, codeMass (fun n h => pos n (kf h)) div] at e
  have lo : (code (denom Q S) K : ℝ) ≤ z := by
    rw [← e]
    exact le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (nonnegative _))
  have le : code (denom Q S) K ≤ z := by exact_mod_cast lo
  obtain ⟨a,ha⟩ := primeProdDvd r.prime (fun p hp => (Nat.modEq_iff_dvd' le).mp (hit p hp))
  have eq := eq_sub_of_add_eq e
  rw [← Nat.cast_sub le, ha, denom, Nat.cast_mul, Nat.cast_mul] at eq
  have nz : (∏ p ∈ S, p) ≠ 0 := prod_ne_zero_iff.mpr fun p h => (r.prime p h).ne_zero
  refine ⟨K, sub, a, ?_⟩
  apply mul_left_cancel₀ (show (↑(∏ p ∈ S, p) : ℝ) ≠ 0 by exact_mod_cast nz)
  rw [← mul_assoc, mul_comm _ (Q : ℝ)]
  exact eq

#print axioms denomErase
#print axioms poolDiv
#print axioms poolZero
#print axioms poolTarget
#print axioms jointTarget
#print axioms cancelPools
end Gap287.G40
