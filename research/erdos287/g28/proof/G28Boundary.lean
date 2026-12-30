import G28Start

/-! Separate and joint obligations at the two marked omissions.
The exact completion of the two positive masks uses the paper transfer. -/
namespace Gap287.G28
open Finset G27

private def good (J : Finset ℕ) : Prop :=
  1129 ∣ ∑ j ∈ J, (Nat.factorial 18) / j

private instance (J : Finset ℕ) : Decidable (good J) := by unfold good; infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem finite :
    ∀ A ∈ ((Icc 7 17).erase 8).powerset, ¬good (insert 18 (insert 8 A)) := by
  decide +kernel

theorem separately :
    (∃ J ⊆ Icc 7 18, 8 ∈ J ∧ 18 ∉ J ∧ 1129 ∣ ∑ j ∈ J, Nat.factorial 18 / j) ∧
    (∃ J ⊆ Icc 7 18, 18 ∈ J ∧ 8 ∉ J ∧ 1129 ∣ ∑ j ∈ J, Nat.factorial 18 / j) := by
  exact ⟨⟨{8,9,11,13,14,15,16,17},by decide +kernel,by decide,by decide,by decide +kernel⟩,
    ⟨{9,10,11,12,15,16,17,18},by decide +kernel,by decide,by decide,by decide +kernel⟩⟩

theorem incompatible {J : Finset ℕ} (sub : J ⊆ Icc 7 18)
    (a : 8 ∈ J) (b : 18 ∈ J) :
    ¬1129 ∣ ∑ j ∈ J, Nat.factorial 18 / j := by
  have h : (J.erase 18).erase 8 ⊆ (Icc 7 17).erase 8 := by
    intro x hx
    obtain ⟨ha,m⟩ := mem_erase.mp hx
    obtain ⟨hb,j⟩ := mem_erase.mp m
    obtain ⟨l,u⟩ := mem_Icc.mp (sub j)
    exact mem_erase.mpr ⟨ha,mem_Icc.mpr ⟨l,by omega⟩⟩
  have f := finite _ (mem_powerset.mpr h)
  rw [insert_erase (mem_erase.mpr ⟨by decide,a⟩ : 8 ∈ J.erase 18),insert_erase b] at f
  exact f

theorem forbidBoth {S : Finset ℕ} {e : ℕ} (he : 0 < e)
    (rangeS : ∀ n ∈ S, 6*1129^e < n ∧ n < 19*1129^e)
    (one : mass S = 1) :
    8*1129^e ∉ S ∨ 18*1129^e ∉ S := by
  have prime : Nat.Prime 1129 := by norm_num
  let t := 1129^e
  have tp : 0 < t := pow_pos (by decide) e
  let F := S.filter (fun n => t ∣ n)
  let J := F.image (fun n => n/t)
  have sub : J ⊆ Icc 7 18 := by
    intro j hj
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hj
    obtain ⟨s,dv⟩ := mem_filter.mp hn
    obtain ⟨lo,up⟩ := rangeS n s
    refine mem_Icc.mpr ⟨?_,?_⟩
    · by_contra! l
      have h := Nat.mul_le_mul_right t (show n/t ≤ 6 by omega)
      rw [Nat.div_mul_cancel dv] at h
      exact lo.not_ge h
    · have h : n/t < 19 := (Nat.div_lt_iff_lt_mul tp).mpr up
      omega
  have key (j : ℕ) (x : j*t ∈ S) : j ∈ J :=
    mem_image.mpr ⟨j*t,mem_filter.mpr ⟨x,dvd_mul_left t _⟩,Nat.mul_div_cancel j tp⟩
  by_contra! both
  apply incompatible sub (key 8 both.1) (key 18 both.2)
  have inj : Set.InjOn (fun n => n/t) ↑F := by
    intro i hi j hj eq
    change i/t = j/t at eq
    rw [← Nat.div_mul_cancel (show t ∣ i from (mem_filter.mp hi).2),
      ← Nat.div_mul_cancel (show t ∣ j from (mem_filter.mp hj).2), eq]
  unfold J
  rw [sum_image inj]
  apply row_dvd one (fun n hn => lt_of_le_of_lt (Nat.zero_le _) (rangeS n hn).1) prime he
  intro n hn dn
  have g : n/t ∈ J := mem_image.mpr ⟨n,mem_filter.mpr ⟨hn,dn⟩,rfl⟩
  obtain ⟨lo,hi⟩ := mem_Icc.mp (sub g)
  exact Nat.dvd_factorial (le_trans (by decide : 1 ≤ 7) lo) hi

#print axioms separately
#print axioms incompatible
#print axioms forbidBoth
end Gap287.G28
