import ReserveInterval
import ReservePower

/-! Install a prescribed prime label with a multiplier in (0.8H,H].
If the label is p itself, the initial factor d already contains it. -/

namespace Gap287.G23.Reserve
open Finset

variable {p N T d j : ℕ} {H A : ℝ}

def Label (A : ℝ) (j : ℕ) : Prop := j.Prime ∧ 13 < j ∧ (j:ℝ) ≤ A

namespace Numbers
variable (s : Numbers N T H A)
include s

theorem label_factor (hp : p.Prime) (g : Gates p A) (div : p ∣ d) (hj : Label A j) :
    ∃ b : ℕ, 0 < b ∧ (b:ℝ) ≤ A ∧ p.Coprime b ∧ b.Coprime g.period ∧ j ∣ d*b := by
  by_cases same : p = j
  · subst j
    exact ⟨1,by decide,by norm_num; linarith only [s.price],by simp,by simp,by simpa⟩
  exact ⟨j,hj.1.pos,hj.2.2,(Nat.coprime_primes hp hj.1).mpr same,
    g.labels _ hj.1 hj.2.1,dvd_mul_left _ _⟩

theorem placement (hp : p.Prime) (g : Gates p A)
    (free : d.Coprime g.period) (div : p ∣ d) (hj : Label A j) :
    ∃ t : ℕ, 0.8*H < t ∧ (t:ℝ) ≤ H ∧ p.Coprime t ∧ j ∣ d*t ∧
      (1 < d*t → d*t < N → Clear N A (d*t)) := by
  obtain ⟨b,pos,small,ub,cb,hit⟩ := s.label_factor hp g div hj
  obtain ⟨z,protect⟩ := g.residue s.price
  have mp := Nat.zero_lt_of_lt (g.main s.price).1
  obtain ⟨a,⟨lt,hom⟩,_⟩ := Signs.class_unique z mp (free.mul_left cb)
  have bp : (0:ℝ) < b := by positivity
  have high := s.hp
  obtain ⟨r,lo,hi,res,ur⟩ := next_unit hp mp g.free lt
    (show 0 ≤ 0.8*H/b by positivity)
  refine ⟨b*r,?_,?_,ub.mul_right ur,?_,?_⟩
  · rw [Nat.cast_mul,mul_comm (b:ℝ)]
    exact (div_lt_iff₀ bp).mp lo
  · have h := mul_le_mul_of_nonneg_right hi bp.le
    rw [add_mul,div_mul_cancel₀ _ bp.ne'] at h
    have cap : 100*(g.period:ℝ)*A ≤ H := (s.period g.small).2
    have cmp := mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (α := ℝ) g.period)
    rw [Nat.cast_mul,mul_comm (b:ℝ)]
    change _ ≤ _ + 2*(g.period:ℝ)*b at h
    linarith only [h,cap,cmp,high]
  · rw [← mul_assoc]
    exact hit.trans (dvd_mul_right _ _)
  · intro one up
    apply protect _ _ one up
    rw [← mul_assoc]
    exact (hom _).mpr res

#print axioms label_factor
#print axioms placement
end Numbers
end Gap287.G23.Reserve
