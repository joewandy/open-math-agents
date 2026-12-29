import Concrete
import Relation

/-!
The statements below are expanded again on a fresh import. Each
cofactor sum is over the entire allowed cap, including sites
unavailable in an actual list.
-/
open Finset Gap287 G25

variable {K D G H p q x y u v M r : ℕ} {T S : Finset ℕ}
  (d : 0 < D) (clear : ∀ j : ℕ, 1 ≤ j → j ≤ K → j ∣ D)
  (top : ∀ t ∈ T, Nat.Prime t ∧ K < 2*t ∧ t ≤ K)
  (g : G = ∏ t ∈ T, t) (gp : 0 < G)
  (p₀ : p.Prime) (q₀ : q.Prime) (pp : K < p) (qq : K < q)
  (pl : G < p) (ql : G < q)
  (sp : (∑ i ∈ Icc 1 K, D/i) < p*(H+1)) (sq : (∑ i ∈ Icc 1 K, D/i) < q*(H+1))
  (unit : ∑ n ∈ S, 1/(n:ℝ) = 1)

include d clear top g gp p₀ q₀ pp qq pl ql sp sq unit

example (bounds : ∀ n ∈ S, 0 < n ∧ n ≤ M) (cp : M < (K+1)*p) (cq : M < (K+1)*q)
    (f : x ∈ S) (fx : p ∣ x) (s : y ∈ S) (sy : q ∣ y)
    (residue : (G:ℤ) ∣ (p:ℤ)*u-(q:ℤ)*v) (room : H^3*(u+v) < G)
    (prime : r.Prime) (hi : K < 2*r) (lo : r ≤ K) (simple : ¬r ∣ D/r)
    (left : ¬r ∣ u) (right : ¬r ∣ v) : p*r ∈ S ↔ q*r ∈ S :=
  sync ⟨⟨d,clear⟩,top,g,gp⟩ ⟨p₀,pp,pl,sp⟩ ⟨q₀,qq,ql,sq⟩ unit bounds cp cq
    f fx s sy residue room prime hi lo simple left right

example (bounds : ∀ n ∈ S, 0 < n ∧ n ≤ M) (cp : M < (K+1)*p) (cq : M < (K+1)*q)
    (f : x ∈ S) (fx : p ∣ x) (s : y ∈ S) (sy : q ∣ y)
    (residue : G ∣ p*u+q*v) (room : H^3*(u+v) < G)
    (pu : 0 < u) (pv : 0 < v) : False :=
  opposite ⟨⟨d,clear⟩,top,g,gp⟩ ⟨p₀,pp,pl,sp⟩ ⟨q₀,qq,ql,sq⟩ unit bounds cp cq
    f fx s sy residue room pu pv

example (bounds : ∀ n ∈ S, 0 < n ∧ n ≤ q*K) (last : q*K ∈ S)
    (k : K.Prime) (simple : ¬K ∣ D/K)
    (order : q < p) (same : G ∣ p-q) (size : H^3 < G)
    (hx : x ∈ S) (dx : p ∣ x) : False :=
  Gap287.G25.maximum ⟨⟨d,clear⟩,top,g,gp⟩ ⟨p₀,pp,pl,sp⟩ ⟨q₀,qq,ql,sq⟩
    unit bounds last k simple order same size hx dx

omit d clear top g gp p₀ q₀ pp qq pl ql sp sq unit in
example {m : ℕ} (lo : 166356582140947119125888621066419 ≤ m)
    (hi : m ≤ 397109260594518929526314772868225)
    (k : ℕ) (hk : 2 ≤ k) (z : Fin k → ℕ) (mono : StrictMono z)
    (first : 1 < z ⟨0,by omega⟩) (total : ∑ i : Fin k, 1/(z i:ℝ) = 1)
    (last : z ⟨k-1, by omega⟩ = m) : 3 ≤ Erdos287.max_gap k z :=
  control_gap m lo hi k hk z mono first total last

omit d clear top g gp p₀ q₀ pp qq pl ql sp sq unit in
example (p q R : ℕ) (gpos : 0 < G) (size : G < (R+1)^2) :
    ∃ u v : ℤ, (u ≠ 0 ∨ v ≠ 0) ∧ |u| ≤ (R:ℤ) ∧ |v| ≤ (R:ℤ) ∧
      (G:ℤ) ∣ (p:ℤ)*u-(q:ℤ)*v :=
  exists_relation p q gpos size

example {R : ℕ} (bounds : ∀ n ∈ S, 0 < n ∧ n ≤ q*K) (last : q*K ∈ S)
    (k : K.Prime) (simple : ¬K ∣ D/K)
    (order : q < p) (hx : x ∈ S) (dx : p ∣ x) (room : H^3*(R+R) < G)
    {i j : ℤ} (nz : i ≠ 0 ∨ j ≠ 0) (l : |i| ≤ (R:ℤ)) (h : |j| ≤ (R:ℤ))
    (matchup : (G:ℤ) ∣ (p:ℤ)*i-(q:ℤ)*j) :
    0 < i*j ∧ K ∣ i.natAbs :=
  every_relation ⟨⟨d,clear⟩,top,g,gp⟩ ⟨p₀,pp,pl,sp⟩ ⟨q₀,qq,ql,sq⟩
    unit bounds last k simple order hx dx room ⟨nz,l,h,matchup⟩

#print axioms Gap287.G24.Rigidity.outside
#print axioms Gap287.G24.Rigidity.atSite
#print axioms Gap287.G24.Rigidity.bit
#print axioms Gap287.G24.Rigidity.packet
#print axioms Gap287.G24.Rigidity.smallZero
#print axioms Gap287.G24.Rigidity.uniqueMass
#print axioms Gap287.G24.Rigidity.relation
#print axioms Gap287.G24.Rigidity.compareGaps
#print axioms Gap287.G25.upper_unit
#print axioms Gap287.G25.cop
#print axioms Gap287.G25.quotient
#print axioms Gap287.G25.small_relation
#print axioms Gap287.G25.agree
#print axioms Gap287.G25.equal_value
#print axioms Gap287.G25.site
#print axioms Gap287.G25.projection
#print axioms Gap287.G25.same_bit
#print axioms Gap287.G25.sync
#print axioms Gap287.G25.opposite
#print axioms Gap287.G25.matching_sites
#print axioms Gap287.G25.maximum
#print axioms Gap287.G25.exists_relation
#print axioms Gap287.G25.same_sign
#print axioms Gap287.G25.every_relation
#print axioms Gap287.G25.other_terms
#print axioms Gap287.G25.two_residues
#print axioms Gap287.G25.forced_hole
#print axioms Gap287.G25.prime_row
#print axioms Gap287.G25.prime_extra
#print axioms Gap287.G25.control_test
#print axioms Gap287.G25.control_base
#print axioms Gap287.G25.control_row
#print axioms Gap287.G25.hole_left
#print axioms Gap287.G25.hole_right
#print axioms Gap287.G25.control_gap
