import G41ClassicalSlice

/-! A disjoint assignment to closed signed windows. All spectral tests
are reduced to arithmetic on the largest or smallest reference lengths. -/

noncomputable section
namespace Gap287.G41.Smooth
open Finset Erdos287 Erdos287.PairPrimeMoment Gap287.Signed
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

abbrev Idx := Bool × Bool × ℕ

def parts (R H : Finset ℕ) (A : ℤ) : Finset Key :=
  ((rect R H).image (key A)).filter (fun k => k.2 ≠ 0)

def topT (r h : ℕ) (A : ℤ) : ℕ := max 1 (4 * A.natAbs * r * h)

def buckets (r h : ℕ) (A : ℤ) : Finset Idx :=
  univ ×ˢ univ ×ˢ range (Nat.log 2 (topT r h A)+1)

def tag (r : ℕ) (k : Key) : Idx :=
  (decide (2*r^2 < k.1), decide (k.2 < 0), Nat.log 2 k.2.natAbs)

def slab (r : ℕ) (i : Idx) : Slice :=
  ⟨if i.1 then 2 * (r:ℝ)^2 else (r:ℝ)^2, 2^i.2.2, i.2.1⟩

def peak (r : ℕ) (ε X D C : ℝ) :=
  30 * X ^ ε * max 1 (2 * (r:ℝ)^2 * C / D)

structure Guard (r h : ℕ) (A : ℤ) (ε X U D C F : ℝ) : Prop where
  base : Ranges ε X U (2 * (r:ℝ)^2) D C (topT r h A)
  div1 : 1 ≤ F
  divisors : ∀ l : ℕ+, U * (r:ℝ)^2 ≤ (l:ℝ) → (l:ℝ) ≤ 8 * (U * (r:ℝ)^2) →
    ((l:ℕ).divisors.card : ℝ) ≤ F
  first : peak r ε X D C ≤ U * (r:ℝ)^2
  second : (topT r h A:ℝ) ≤ U * (r:ℝ)^2
  tall : 100 * Real.exp 6 ≤ height U ((r:ℝ)^2) C (peak r ε X D C) (topT r h A)

variable {R H : Finset ℕ} {A : ℤ} {r h : ℕ} {K M ε X U D C F : ℝ} {k : Key} {i : Idx}

theorem buckets_card (r h : ℕ) (A : ℤ) :
    (buckets r h A).card = 4 * (Nat.log 2 (topT r h A)+1) := by
  simp only [buckets, card_product, card_univ, Fintype.card_bool, card_range]
  ring

theorem key_bounds (b : Box R H A r h K) (hk : k ∈ parts R H A) :
    r^2 ≤ k.1 ∧ k.1 ≤ 4*r^2 ∧ 0 < k.2.natAbs ∧ k.2.natAbs ≤ topT r h A := by
  obtain ⟨im,nz⟩ := mem_filter.mp hk
  have pos : 0 < k.2.natAbs := Int.natAbs_pos.mpr nz
  obtain ⟨p,hp,rfl⟩ := mem_image.mp im
  obtain ⟨p₁,p₂⟩ := mem_product.mp hp
  obtain ⟨r₁,f₁⟩ := mem_product.mp p₁
  obtain ⟨r₂,f₂⟩ := mem_product.mp p₂
  obtain ⟨l₁,v₁⟩ := mem_Ico.mp (b.rows r₁)
  obtain ⟨l₂,v₂⟩ := mem_Ico.mp (b.rows r₂)
  have a₁ := (mem_Ioc.mp (b.freq f₁)).2
  have a₂ := (mem_Ioc.mp (b.freq f₂)).2
  refine ⟨?_,?_,pos,?_⟩
  · simpa [key,typeIFirstNativeKey,typeIFirstNativeModulus,sq] using Nat.mul_le_mul l₁ l₂
  · simp only [key,typeIFirstNativeKey,typeIFirstNativeModulus,one_pow,one_mul]
    exact (Nat.mul_le_mul v₁.le v₂.le).trans_eq (by ring)
  · simp only [key,typeIFirstNativeKey,typeIFirstNativeFrequency,Int.natAbs_mul]
    apply le_trans _ (le_max_right _ _)
    calc
      _ ≤ A.natAbs * (((p.1.2:ℤ) * p.2.1).natAbs + ((p.2.2:ℤ) * p.1.1).natAbs) :=
        Nat.mul_le_mul_left _ (Int.natAbs_sub_le _ _)
      _ ≤ A.natAbs * (h*(2*r)+h*(2*r)) := by
        simp only [Int.natAbs_mul, Int.natAbs_natCast]
        exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul a₁ v₂.le)
          (Nat.mul_le_mul a₂ v₁.le))
      _ = _ := by ring

theorem tag_mem (b : Box R H A r h K) (hk : k ∈ parts R H A) : tag r k ∈ buckets r h A := by
  exact mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨mem_univ _,
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) (key_bounds b hk).2.2.2))⟩⟩

theorem win_of {n : ℕ} {t : ℝ} (p : 0 < n) (l : t ≤ n) (v : (n:ℝ) ≤ 2*t) :
    n ∈ win t := mem_filter.mpr ⟨mem_Icc.mpr ⟨p,Nat.le_floor v⟩,l⟩

theorem tag_keys (b : Box R H A r h K) (hk : k ∈ parts R H A) :
    k ∈ (slab r (tag r k)).keys := by
  obtain ⟨lo,hi,nz,_⟩ := key_bounds b hk
  apply mem_product.mpr
  constructor
  · have p := (pow_pos b.pos 2).trans_le lo
    simp only [slab,tag,decide_eq_true_eq]
    split
    · rename_i h₀
      apply win_of p (by exact_mod_cast h₀.le)
      rw [← mul_assoc]
      norm_num
      exact_mod_cast hi
    · rename_i h₀
      exact win_of p (by exact_mod_cast lo) (by exact_mod_cast le_of_not_gt h₀)
  · refine mem_image.mpr ⟨k.2.natAbs, ?_, ?_⟩
    · have t := Nat.lt_pow_succ_log_self (by decide : 1 < 2) k.2.natAbs
      rw [pow_succ, mul_comm] at t
      exact win_of nz (by simp only [slab,tag]; exact_mod_cast Nat.pow_log_le_self 2 nz.ne')
        (by simp only [slab,tag]; exact_mod_cast t.le)
    · simp only [slab,tag,signed,decide_eq_true_eq]
      split <;> omega

theorem limits (hi : i ∈ buckets r h A) :
    (r:ℝ)^2 ≤ (slab r i).V ∧ (slab r i).V ≤ 2*(r:ℝ)^2 ∧
    1 ≤ (slab r i).T ∧ (slab r i).T ≤ (topT r h A:ℝ) := by
  have n := Nat.le_of_lt_succ (mem_range.mp (mem_product.mp (mem_product.mp hi).2).2)
  have top : 0 < topT r h A := Nat.zero_lt_one.trans_le (le_max_left _ _)
  have p := (Nat.pow_le_pow_right (by decide : 0 < 2) n).trans
    (Nat.pow_log_le_self 2 top.ne')
  simp only [slab]
  refine ⟨?_,?_,one_le_pow₀ (by norm_num), by exact_mod_cast p⟩ <;>
    split <;> nlinarith only [sq_nonneg (r:ℝ)]

theorem Guard.valid (g : Guard r h A ε X U D C F) (rp : 0 < r)
    (hi : i ∈ buckets r h A) : (slab r i).Valid ε X U D C F := by
  obtain ⟨vl,vu,tl,tu⟩ := limits hi
  have u := zero_lt_one.trans g.base.u
  have d := zero_lt_one.trans_le g.base.d
  have c := zero_lt_one.trans_le g.base.c
  have x := zero_lt_one.trans_le g.base.cap
  have r1 : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r from rp)
  have r2 : (1:ℝ) ≤ (r:ℝ)^2 := one_le_pow₀ r1
  have l := mul_le_mul_of_nonneg_left vl u.le
  refine ⟨⟨g.base.eps,g.base.eps1,g.base.cap,g.base.u,r2.trans vl,g.base.d,g.base.c,tl,
    g.base.ux,vu.trans g.base.vx,g.base.dx,g.base.cx,tu.trans g.base.tx⟩,
    ⟨g.div1,?_⟩,?_,tu.trans (g.second.trans l)⟩
  · intro a lo top
    refine g.divisors a (l.trans lo) (top.trans ?_)
    have k := mul_le_mul_of_nonneg_left vu u.le
    exact (mul_le_mul_of_nonneg_left k (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)
  intro P p t
  have top : P ≤ peak r ε X D C := by
    apply t.trans
    unfold peak
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact max_le_max le_rfl (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right vu c.le) d.le)
  refine ⟨g.tall.trans ?_, top.trans (g.first.trans l)⟩
  have pp := zero_lt_one.trans_le p
  have tp := zero_lt_one.trans_le tl
  unfold height
  apply div_le_div₀
  · exact mul_nonneg (mul_nonneg (zero_le_one.trans (r2.trans vl)) c.le) (Real.sqrt_nonneg _)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right vl c.le) (Real.sqrt_nonneg _)
  · positivity
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul top tu tp.le
    (pp.trans_le top).le)) (by positivity)

#print axioms buckets_card
#print axioms key_bounds
#print axioms tag_mem
#print axioms tag_keys
#print axioms Guard.valid
end Gap287.G41.Smooth
end
