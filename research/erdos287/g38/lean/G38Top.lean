import G38End

namespace Gap287.G38
open Finset

set_option maxHeartbeats 22000000 in
/-- Every possible modular row containing 10, before any other constraints. -/
theorem mask3181 :
    ∀ A ∈ (Icc 1 10 : Finset ℕ).powerset, 10 ∈ A →
      (∑ j ∈ A, 2520 / j) % 3181 = 0 → A = {3,4,5,7,8,9,10} := by
  decide +kernel


variable {M p r z : ℕ} {A : Finset ℕ}

/-- The row in the very same set being tested, including every zero entry.
    The filter/image argument follows G28's realRow, now specialized to 10. -/
theorem exactAnchor (hr : 0 < r)
    (sub : A ⊆ Icc 2 (10*3181^r)) (last : 10*3181^r ∈ A) (one : mass A = 1) :
    ∀ j : ℕ, j*3181^r ∈ A ↔ j ∈ ({3,4,5,7,8,9,10} : Finset ℕ) := by
  let t : ℕ := 3181^r
  have tp : 0 < t := pow_pos (by decide) _
  let F := A.filter (fun n => t ∣ n)
  let C := F.image (fun n => n/t)
  have cof (n : ℕ) (hn : n ∈ F) : n/t ∈ Icc 1 10 := by
    obtain ⟨hnA,dv⟩ := mem_filter.mp hn
    obtain ⟨pos,le⟩ := mem_Icc.mp (sub hnA)
    refine mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le tp).mpr (by
      rw [one_mul]; exact Nat.le_of_dvd (by omega) dv), ?_⟩
    exact Nat.le_of_mul_le_mul_right (by rw [Nat.div_mul_cancel dv]; exact le) tp
  have inj : Set.InjOn (fun n => n/t) ↑F := by
    intro i hi j hj eq
    change i/t = j/t at eq
    rw [← Nat.div_mul_cancel (show t ∣ i from (mem_filter.mp hi).2),
        ← Nat.div_mul_cancel (show t ∣ j from (mem_filter.mp hj).2), eq]
  have inside : C ⊆ Icc 1 10 := by
    intro j hj
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hj
    exact cof n hn
  have endpt : 10 ∈ C := mem_image.mpr ⟨10*t,mem_filter.mpr ⟨last,dvd_mul_left t 10⟩,
    Nat.mul_div_cancel _ tp⟩
  have clear : ∀ j ∈ (Icc 1 10 : Finset ℕ), j ∣ 2520 := by decide
  have legal : 3181 ∣ ∑ j ∈ C, 2520/j := by
    unfold C
    rw [sum_image inj]
    apply row_dvd one (fun n hn => lt_of_lt_of_le (by decide : 0 < 2) (mem_Icc.mp (sub hn)).1)
      rowPrime hr
    exact fun n hn dv => clear _ (cof n (mem_filter.mpr ⟨hn,dv⟩))
  intro j
  rw [← mask3181 C (mem_powerset.mpr inside) endpt (Nat.mod_eq_zero_of_dvd legal)]
  constructor
  · exact fun hj => mem_image.mpr ⟨j*t,mem_filter.mpr ⟨hj,dvd_mul_left t j⟩,
      Nat.mul_div_cancel _ tp⟩
  · intro hj
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hj
    obtain ⟨sel,dv⟩ := mem_filter.mp hn
    change n/t*t ∈ A
    rwa [Nat.div_mul_cancel dv]

#print axioms mask3181
#print axioms exactAnchor
end Gap287.G38
