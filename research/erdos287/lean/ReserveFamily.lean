import ReserveBlocks

/-! A common sparse set of sites covers all rows at once. -/

noncomputable section
namespace Gap287.G23.Reserve
open Finset
open scoped Classical

variable {N T : ℕ} {H A : ℝ}

def family (N T : ℕ) (H A : ℝ) (D : ℕ → Finset ℕ) : Finset ℕ :=
  T.primesLE.biUnion fun p => (D p).biUnion (pool N T H A)

theorem prime_count (T : ℕ) : #T.primesLE ≤ T := by
  have sub : T.primesLE ⊆ Icc 1 T := by
    intro p hp
    obtain ⟨lt,pr⟩ := Nat.mem_primesLE.mp hp
    exact mem_Icc.mpr ⟨pr.pos,lt⟩
  simpa [Nat.card_Icc] using card_le_card sub

theorem family_size {D : ℕ → Finset ℕ} (A : ℝ)
    (counts : ∀ p ∈ T.primesLE, #(D p) = ⌈H^6⌉₊) :
    #(family N T H A D) ≤ T*⌈H^6⌉₊*(⌊H⌋₊+1) := by
  have pool_count (d : ℕ) : #(pool N T H A d) ≤ ⌊H⌋₊+1 :=
    (card_filter_le _ _).trans (card_image_le.trans (card_range _).le)
  rw [mul_assoc]
  refine le_trans (card_biUnion_le_card_mul T.primesLE _ _ ?_)
    (Nat.mul_le_mul_right _ (prime_count T))
  intro p hp
  rw [← counts p hp]
  exact card_biUnion_le_card_mul _ _ _ (fun d _ => pool_count d)

namespace Numbers
variable (s : Numbers N T H A)
include s

theorem common :
    ∃ S : Finset ℕ, (#S:ℝ) ≤ N/1000 ∧ (∀ n ∈ S, Site N T A n) ∧
      ∀ p ∈ T.primesLE, ∃ D : Finset ℕ, H^6 ≤ (#D:ℝ) ∧
        ∀ d ∈ D, p^Nat.log p T ∣ d ∧ (N:ℝ)/(2*H) < d ∧
          ∀ j, Label A j → ∃ n ∈ S, d ∣ n ∧ j ∣ n := by
  choose! D counts rows using fun p (hp : p ∈ T.primesLE) => s.row hp
  refine ⟨family N T H A D,?_,?_,?_⟩
  · have size := Nat.cast_le (α := ℝ) |>.mpr (family_size (N := N) A counts)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at size
    exact size.trans ((mul_le_mul_of_nonneg_left
      (add_le_add_left (Nat.floor_le s.hp.le) _) (by positivity)).trans s.sparse)
  · intro n hn
    obtain ⟨p,_,hm⟩ := mem_biUnion.mp hn
    obtain ⟨d,_,h⟩ := mem_biUnion.mp hm
    exact (mem_filter.mp h).2
  · intro p hp
    refine ⟨D p,by rw [counts p hp]; exact s.count.1,?_⟩
    intro d hd
    obtain ⟨div,lo,cover⟩ := rows p hp d hd
    refine ⟨div,lo,fun j hj => ?_⟩
    obtain ⟨n,hn,dv,hit⟩ := cover j hj
    exact ⟨n,mem_biUnion.mpr ⟨p,hp,mem_biUnion.mpr ⟨d,hd,hn⟩⟩,dv,hit⟩

#print axioms common
end Numbers
#print axioms prime_count
#print axioms family_size
end Gap287.G23.Reserve
end
