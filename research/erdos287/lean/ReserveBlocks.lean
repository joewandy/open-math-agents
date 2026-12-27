import ReservePlacement

/-! Each prime gets a row of distinct d. A row only needs multipliers
t ≤ H, even though every d must serve every prime label. -/

noncomputable section
namespace Gap287.G23.Reserve
open Finset
open scoped Classical

variable {p N T d t : ℕ} {H A : ℝ}

structure Site (N T : ℕ) (A : ℝ) (n : ℕ) : Prop where
  even : Even n
  dvd : n ∣ Nat.lcmUpto T
  lo : N ≤ 2*n
  hi : n < N
  clear : Clear N A n

def pool (N T : ℕ) (H A : ℝ) (d : ℕ) : Finset ℕ :=
  ((range (⌊H⌋₊+1)).image (fun t => d*t)).filter (Site N T A)

def Covers (N T : ℕ) (H A : ℝ) (p d : ℕ) : Prop :=
  p ^ Nat.log p T ∣ d ∧ (N:ℝ) / (2 * H) < d ∧
    ∀ j, Label A j → ∃ n ∈ pool N T H A d, d ∣ n ∧ j ∣ n

namespace Numbers
variable (s : Numbers N T H A)
include s

theorem between (lo : 0.75*(N:ℝ) < d*H) (hi : (d:ℝ)*H ≤ 0.85*N)
    (start : 0.8*H < t) (stop : (t:ℝ) ≤ H) : 1 < d*t ∧ N ≤ 2*(d*t) ∧ d*t < N := by
  have l := mul_le_mul_of_nonneg_left start.le (Nat.cast_nonneg (α := ℝ) d)
  have u := mul_le_mul_of_nonneg_left stop (Nat.cast_nonneg (α := ℝ) d)
  have main : 1 < (d:ℝ)*t ∧ (N:ℝ) ≤ 2*(d*t) ∧ (d:ℝ)*t < N := by
    constructor
    · linarith only [l,lo,s.many]
    constructor <;> linarith only [l,lo,s.many,u,hi]
  exact_mod_cast main

theorem block (hp : p ∈ T.primesLE) (g : Gates p A) :
    ∃ C : Finset ℕ, #C = ⌈H^6⌉₊ ∧ ∀ c ∈ C, c.Coprime g.period ∧ p.Coprime c ∧
      0.75*(N:ℝ) < ((seed p T*c:ℕ):ℝ)*H ∧ ((seed p T*c:ℕ):ℝ)*H ≤ 0.85*N := by
  obtain ⟨pos,ub,_,_⟩ := seed_spec hp
  have h := s.hp
  have r : 0 < (seed p T:ℝ)*H := by positivity
  obtain ⟨C,count,good⟩ := windows (Nat.mem_primesLE.mp hp).2 (g.main s.price).1 g.free
    (show 0 ≤ 0.75*(N:ℝ)/(seed p T*H) by positivity) ⌈H^6⌉₊
  refine ⟨C,count,fun c hc => ?_⟩
  obtain ⟨lo,hi,unit,free⟩ := good c hc
  refine ⟨unit,free,?_⟩
  rw [Nat.cast_mul,mul_comm (seed p T:ℝ),mul_assoc]
  refine ⟨(div_lt_iff₀ r).mp lo,?_⟩
  have cap := mul_le_mul_of_nonneg_right hi r.le
  rw [add_mul,div_mul_cancel₀ _ r.ne'] at cap
  have size : (g.period:ℝ) ≤ H := (s.period g.small).1
  linarith only [cap,s.space ub size]

theorem row (hp : p ∈ T.primesLE) :
    ∃ D : Finset ℕ, #D = ⌈H^6⌉₊ ∧ ∀ d ∈ D, Covers N T H A p d := by
  have pr := (Nat.mem_primesLE.mp hp).2
  obtain ⟨g⟩ := choose_gates pr s.price
  obtain ⟨C,count,good⟩ := s.block hp g
  obtain ⟨pos,_,ev,dv⟩ := seed_spec hp
  refine ⟨C.image (fun c => seed p T*c),?_,?_⟩
  · rw [card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left pos h),count]
  intro d hd
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hd
  obtain ⟨unit,pc,lo,hi⟩ := good c hc
  have div : p^Nat.log p T ∣ seed p T*c :=
    (dvd_mul_right _ (parity p)).trans (dvd_mul_right _ _)
  have free := (seed_free hp g.free g.odd).mul_left unit
  refine ⟨div,?_,fun j label => ?_⟩
  · have h := s.hp
    rw [div_lt_iff₀ (by positivity)]
    linarith only [lo,s.np]
  obtain ⟨t,start,stop,tc,hit,clear⟩ := s.placement pr g free (dv.trans div) label
  obtain ⟨low,min,up⟩ := s.between lo hi start stop
  refine ⟨seed p T*c*t,mem_filter.mpr ⟨?_,?_⟩,dvd_mul_right _ _,hit⟩
  · exact mem_image.mpr ⟨t,mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor stop)),rfl⟩
  · exact ⟨(ev.mul_right _).mul_right _,s.smooth hp pc tc low up,min,up,clear low up⟩

#print axioms between
#print axioms block
#print axioms row
end Numbers
end Gap287.G23.Reserve
end
