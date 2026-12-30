import G27Joint

/-! Check the statement on a fresh import, spelling out both the conditional
and unconditional forms. All additional requirements in P concern marked
positions. No condition is imposed on other gaps. -/
open Gap287.G27 Finset

example {M : ℕ} {R F W : Finset ℕ} (big : 2^17000 ≤ M)
    (rows : ∀ q ∈ R, M < 1048577*q ∧ ∃ p i : ℕ, p.Prime ∧ 0 < i ∧ q = p^i)
    (sites : ∀ n ∈ F, 2 ≤ n ∧ n ≤ M ∧ ∃ q ∈ R, q ∣ n)
    (last : M ∈ W) (bounds : ∀ n ∈ W, 2 ≤ n ∧ n ≤ M)
    (unit : (∑ n ∈ W, 1 / (n:ℚ)) = 1) :
    (∃ S : Finset ℕ, (2 ∈ S ∧ (∀ n ∈ S, 2 ≤ n ∧ n ≤ M) ∧
      (∑ n ∈ S, 1 / (n:ℚ)) = 1 ∧
      (∀ n, (∃ q ∈ R, q ∣ n) → (n ∈ S ↔ n ∈ F))) ∧ M ∈ S) ↔
      (∀ q ∈ R, ¬ q ∣ (∑ n ∈ F, 1 / (n:ℚ)).den) ∧
      ((∃ q ∈ R, q ∣ M) → M ∈ F) :=
  atKnownMaximum big rows sites last bounds unit

example {M : ℕ} {R : Finset ℕ} (big : 2^17000 ≤ M)
    (rows : ∀ q ∈ R, M < 1048577*q ∧ ∃ p i : ℕ, p.Prime ∧ 0 < i ∧ q = p^i)
    (P : Finset ℕ → Prop) :
    (∃ S : Finset ℕ, M ∈ S ∧ (∀ n ∈ S, 2 ≤ n ∧ n ≤ M) ∧
       (∑ n ∈ S, 1 / (n:ℚ)) = 1 ∧ P (S.filter (fun n => ∃ q ∈ R, q ∣ n))) ↔
      (∀ p i : ℕ, p.Prime → 0 < i → p^i ∣ M → M < p^(i+1) →
        ∃ G : Finset ℕ, M ∈ G ∧ (∀ n ∈ G, 2 ≤ n ∧ n ≤ M ∧ p^i ∣ n) ∧
          ¬p^i ∣ (∑ n ∈ G, 1/(n:ℚ)).den) ∧
      ∃ F : Finset ℕ, (∀ n ∈ F, 2 ≤ n ∧ n ≤ M ∧ ∃ q ∈ R, q ∣ n) ∧
        (∀ q ∈ R, ¬ q ∣ (∑ n ∈ F.filter (fun n => q ∣ n), 1/(n:ℚ)).den) ∧
        ((∃ q ∈ R, q ∣ M) → M ∈ F) ∧ P F :=
  jointProjection big rows P

example {M B : ℕ} {R F : Finset ℕ}
    (hb : 6 ≤ B) (lo : B^2 ≤ M) (hi : M < (B+1)^2)
    (rows : ∀ q ∈ R, B < q ∧ ∃ p i : ℕ, p.Prime ∧ 0 < i ∧ q = p^i)
    (sites : ∀ n ∈ F, 2 ≤ n ∧ n ≤ M ∧ ∃ q ∈ R, q ∣ n)
    (room : (∑ n ∈ F, 1/(n:ℚ)) + 4 * (Nat.primeCounting B:ℚ)/B ≤ 1/2) :
    (∃ S : Finset ℕ, 2 ∈ S ∧ (∀ n ∈ S, 2 ≤ n ∧ n ≤ M) ∧
      (∑ n ∈ S, 1 / (n:ℚ)) = 1 ∧
      (∀ n, (∃ q ∈ R, q ∣ n) → (n ∈ S ↔ n ∈ F))) ↔
    (∀ q ∈ R, ¬ q ∣ (∑ n ∈ F, 1/(n:ℚ)).den) :=
  projectWithRoom hb lo hi rows sites room

example {p i D : ℕ} {F : Finset ℕ} (hp : p.Prime) (hi : 0 < i)
    (hD : 0 < D) (hfree : ¬p ∣ D)
    (hdiv : ∀ n ∈ F, p^i ∣ n → n/p^i ∣ D) :
    (¬ p^i ∣ (∑ n ∈ F, 1/(n:ℚ)).den) ↔
      p ∣ ∑ n ∈ F.filter (fun n => p^i ∣ n), D / (n/p^i) :=
  topLocal hp hi hD hfree hdiv

#print axioms Gap287.G27.smallGrid
#print axioms Gap287.G27.denHit
#print axioms Gap287.G27.necessaryRows
#print axioms Gap287.G27.extendPattern
#print axioms Gap287.G27.powerRowLocal
#print axioms Gap287.G27.topLocal
#print axioms Gap287.G27.fillGrid
#print axioms Gap287.G27.cancelLeadingPower
#print axioms Gap287.G27.carryGrid
#print axioms Gap287.G27.forceStep
#print axioms Gap287.G27.shortSize
#print axioms Gap287.G27.augmentedSize
#print axioms Gap287.G27.shortRoot
#print axioms Gap287.G27.shortLarge
#print axioms Gap287.G27.projectWithRoom
#print axioms Gap287.G27.shortProjection
#print axioms Gap287.G27.rowwise
#print axioms Gap287.G27.needEndpoint
#print axioms Gap287.G27.endpointPower
#print axioms Gap287.G27.endpointProjection
#print axioms Gap287.G27.atKnownMaximum
#print axioms Gap287.G27.chosenOn_valid
#print axioms Gap287.G27.jointProjection
#print axioms Gap287.G27.maximumCriterion
