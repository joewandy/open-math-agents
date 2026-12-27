import Dimensions

/-!
Pass from labeled cells to the actual integer cofactors. A separation
of the prime ranges gives injectivity, so no multiplicities appear in
the final Fourier energy. Erasures can be chosen directly on cofactors.
-/

open Finset
namespace Gap287.G23.Rect

variable {p a : ℕ} {R T L ℓ : ℝ} {A B E : Finset ℕ}

def cofactor (a : ℕ) (e : ℕ × ℕ) := a * e.1 * e.2

def cofactors (a : ℕ) (A B : Finset ℕ) := (A ×ˢ B).image (cofactor a)

/-- The two primes of a cell are determined by the cofactor. -/
theorem Rectangle.injective (rect : Rectangle p a R T A B) (sep : Disjoint A B) :
    Set.InjOn (cofactor a) ↑(A ×ˢ B) := by
  rintro ⟨r,s⟩ hs ⟨i,j⟩ hj eq
  obtain ⟨ra, sb⟩ := mem_product.mp hs
  obtain ⟨ia, jb⟩ := mem_product.mp hj
  have pr := (rect.rows r ra).1
  have pi := (rect.rows i ia).1
  have pj := (rect.cols j jb).1
  have pa : 0 < a := by
    have pos := (rect.small r ra s sb).1
    by_contra! h
    rw [show a = 0 by omega, zero_mul, zero_mul] at pos
    omega
  change a*r*s = a*i*j at eq
  rw [mul_assoc, mul_assoc a i] at eq
  have prod := Nat.eq_of_mul_eq_mul_left pa eq
  have dv : r ∣ i*j := prod ▸ dvd_mul_right r s
  have same : r = i := by
    rcases pr.dvd_mul.mp dv with l | rj
    · exact (Nat.prime_dvd_prime_iff_eq pr pi).mp l
    · have bad := (Nat.prime_dvd_prime_iff_eq pr pj).mp rj
      exact False.elim (disjoint_left.mp sep ra (bad.symm ▸ jb))
  subst i
  exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left pr.pos prod)

theorem Rectangle.card (rect : Rectangle p a R T A B) (sep : Disjoint A B) :
    #(cofactors a A B) = #A * #B := by
  rw [cofactors, card_image_of_injOn (rect.injective sep), card_product]

variable [Fact p.Prime] {h : ZMod p}

/-- The exact energy lower bound after arbitrary deletions of cofactors. -/
theorem Rectangle.cofactor_energy (rect : Rectangle p a R T A B)
    (sep : Disjoint A B) (tp : 0 < T) (nz : h ≠ 0)
    (erase : 32*#E ≤ #(cofactors a A B)) :
    (#A:ℝ) * #B / (128*T^2) ≤
      ∑ j ∈ cofactors a A B \ E, (((h / (j:ZMod p)).valMinAbs:ℝ)/p)^2 := by
  let F := cofactor a
  let V := A ×ˢ B
  let D := V.filter (fun e => F e ∈ E)
  have inj : Set.InjOn F ↑V := rect.injective sep
  have sub : D ⊆ V := filter_subset _ _
  have size : #D ≤ #E := card_le_card_of_injOn F
    (fun _ he => (mem_filter.mp he).2) (inj.mono sub)
  rw [rect.card sep] at erase
  have erased := (Nat.mul_le_mul_left 32 size).trans erase
  have eq : (V \ D).image F = cofactors a A B \ E := by
    ext j
    constructor
    · intro hj
      obtain ⟨e, he, rfl⟩ := mem_image.mp hj
      obtain ⟨ev, nd⟩ := mem_sdiff.mp he
      exact mem_sdiff.mpr ⟨mem_image_of_mem F ev, fun he => nd (mem_filter.mpr ⟨ev, he⟩)⟩
    · intro hj
      obtain ⟨hv, ne⟩ := mem_sdiff.mp hj
      obtain ⟨e, he, rfl⟩ := mem_image.mp hv
      exact mem_image.mpr ⟨e, mem_sdiff.mpr ⟨he, fun hd => ne (mem_filter.mp hd).2⟩, rfl⟩
  rw [← eq, sum_image (inj.mono (show V \ D ⊆ V from sdiff_subset))]
  exact rect.energy tp nz erased

/-- The margin used before Fourier inversion, stated directly on
the set of distinct remaining cofactors. -/
theorem Rectangle.above_log (rect : Rectangle p a R (160*ℓ) A B)
    (sep : Disjoint A B) (pos : 0 < L) (ell : 0 < ℓ)
    (many : 375000 * L * ℓ^2 < #A) (cols : 10 < #B) (nz : h ≠ 0)
    (erase : 32*#E ≤ #(cofactors a A B)) :
    L < ∑ j ∈ cofactors a A B \ E, (((h / (j:ZMod p)).valMinAbs:ℝ)/p)^2 :=
  (margin pos ell many cols).trans_le (rect.cofactor_energy sep (by positivity) nz erase)

#print axioms Rectangle.injective
#print axioms Rectangle.card
#print axioms Rectangle.cofactor_energy
#print axioms Rectangle.above_log
end Gap287.G23.Rect
