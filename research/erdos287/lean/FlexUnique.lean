import FlexFrame

/-!
No prime factor of any original label divides any permitted multiplier.
Hence changing each label by its own factor keeps all labels distinct.
-/

noncomputable section
namespace Gap287.G23.Flex

open Finset Real Rect OddSupport
open scoped Classical

variable {n x j k p r c : ℕ} {a b q Z : ℝ} (g : Frame n x a b q Z)

theorem Frame.row_large (hr : r ∈ narrow g.u) : limit q < (r:ℝ) := by
  unfold limit
  linarith only [(g.row hr).2.1,g.s.basic.wide,g.s.basic.bp,g.s.ub]

theorem Frame.col_large (hc : c ∈ broad g.v) : limit q < (c:ℝ) := by
  unfold limit
  linarith only [(g.col hc).2.1,g.qb,g.s.basic.bp,g.s.ub]

include g in
theorem Frame.upper_large (hj : j ∈ upper x) : limit q < (j:ℝ) := by
  unfold limit
  linarith only [(mem_upper.mp hj).2.1,g.s.xlarge,g.s.basic.wide,g.s.basic.bp,g.s.ub]

theorem Frame.rough (hj : j ∈ g.sites) (pr : p.Prime) (dv : p ∣ j) : limit q < p := by
  rcases mem_union.mp hj with h | h
  · rw [(Nat.prime_dvd_prime_iff_eq pr (mem_upper.mp h).1).mp dv]
    exact g.upper_large h
  obtain ⟨⟨r,c⟩,rc,rfl⟩ := mem_image.mp h
  obtain ⟨hr,hc⟩ := mem_product.mp rc
  simp only [cofactor,one_mul] at dv
  rcases pr.dvd_mul.mp dv with dr | dc
  · rw [(Nat.prime_dvd_prime_iff_eq pr (g.row hr).1).mp dr]
    exact g.row_large hr
  · rw [(Nat.prime_dvd_prime_iff_eq pr (g.col hc).1).mp dc]
    exact g.col_large hc

theorem Frame.coprime (hj : j ∈ g.sites) (cap : 0 < k ∧ (k:ℝ) ≤ limit q) :
    j.Coprime k := by
  apply Nat.coprime_of_dvd
  intro p pr dj dk
  exact (cap.2.trans_lt (g.rough hj pr dj)).not_ge (by exact_mod_cast Nat.le_of_dvd cap.1 dk)

theorem Frame.injective {S : Finset ℕ} (sub : S ⊆ g.sites) (m : ℕ → ℕ)
    (choose : ∀ j ∈ S, 0 < m j ∧ (m j:ℝ) ≤ limit q) :
    Set.InjOn (fun j => m j*j) ↑S := by
  intro j hj k hk eq
  change m j*j = m k*k at eq
  have left : j ∣ m k*k := eq ▸ dvd_mul_left j (m j)
  have right : k ∣ m j*j := eq.symm ▸ dvd_mul_left k (m k)
  exact Nat.dvd_antisymm
    ((g.coprime (sub hj) (choose k hk)).dvd_of_dvd_mul_left left)
    ((g.coprime (sub hk) (choose j hj)).dvd_of_dvd_mul_left right)

#print axioms Frame.row_large
#print axioms Frame.col_large
#print axioms Frame.upper_large
#print axioms Frame.rough
#print axioms Frame.coprime
#print axioms Frame.injective
end Gap287.G23.Flex
end
