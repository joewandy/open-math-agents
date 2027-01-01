import G41Small

/-! Count the ordered prime lists at their actual product cutoff. Once
the tail is fixed, multiplication by its product permutes the reduced
classes at every small modulus. -/
noncomputable section
namespace Gap287.G41.Short
open Finset Real Substitution
open scoped Classical
set_option maxHeartbeats 2100000

variable {V u : ℝ} {a q r : ℕ} {x y : List ℕ}

private theorem splitCount (V : ℝ) (a : ℕ) (x : List ℕ) (S : Finset ℕ) :
    ∑ n ∈ S, Term.count V (a::x) n =
      ∑ y ∈ lists V x, (((bin V a).filter fun p => p*y.prod ∈ S).card:ℝ) := by
  unfold Term.count Switched.fibre
  rw [← Nat.cast_sum,sum_card_fiberwise_eq_card_filter,natCast_card_filter,
    sumLists,sum_comm]
  apply sum_congr rfl
  intro y _
  rw [natCast_card_filter]
  apply sum_congr rfl
  intro p _
  by_cases m : p*y.prod ∈ S <;> simp only [List.prod_cons,m,if_true,if_false]

private theorem tailUnit (vp : 0 < V) (hq : q ∈ small V)
    (good : ∀ b ∈ x, 4 ≤ b) (hy : y ∈ lists V x) : y.prod.Coprime q := by
  induction x generalizing y with
  | nil =>
    rw [lists,mem_singleton] at hy
    simp [hy]
  | cons b x ih =>
    rw [lists] at hy
    obtain ⟨⟨p,z⟩,m,rfl⟩ := mem_image.mp hy
    obtain ⟨hp,hz⟩ := mem_product.mp m
    obtain ⟨pr,hp'⟩ := (memBin vp).mp hp
    rw [Reverse.physicalInterval vp] at hp'
    obtain ⟨l,t⟩ := mem_Icc.mp hq
    have lo : (4:ℝ) ≤ b := by exact_mod_cast good b (.head _)
    have qp : (q:ℝ) < p := calc
      (q:ℝ) ≤ exp (0.027 * V) := (Nat.le_floor_iff (exp_pos _).le).mp t
      _ < exp (V*((b:ℝ)/68)) := exp_lt_exp.mpr (by
        rw [mul_comm (0.027:ℝ)]
        exact mul_lt_mul_of_pos_left (by linarith only [lo]) vp)
      _ ≤ p := hp'.1
    have lt : q < p := by exact_mod_cast qp
    change (p::z).prod.Coprime q
    rw [List.prod_cons,Nat.coprime_mul_iff_left]
    exact ⟨pr.coprime_iff_not_dvd.mpr (fun d => lt.not_ge (Nat.le_of_dvd l d)),
      ih (fun c hc => good c (.tail _ hc)) hz⟩

private theorem pullback {m : ℕ} (hm : m.Coprime q) (hr : r.Coprime q) :
    ∃ s : ℕ, s.Coprime q ∧ ∀ p : ℕ, p*m ≡ r [MOD q] ↔ p ≡ s [MOD q] := by
  let t := Nat.chineseRemainder hm 0 r
  obtain ⟨s,hs⟩ := Nat.modEq_zero_iff_dvd.mp t.property.1
  have e : s*m ≡ r [MOD q] := by rw [mul_comm,← hs]; exact t.property.2
  exact ⟨s,(Nat.coprime_mul_iff_left.mp (Marked.unitLift e hr)).1,fun _ =>
    ⟨fun f => Nat.ModEq.cancel_right_of_coprime hm.symm.gcd_eq_one (f.trans e.symm),
      fun f => (f.mul_right m).trans e⟩⟩

private theorem reciprocal (hv : 1 ≤ V) (ha : a ≤ 64) :
    ∑ p ∈ bin V a, 1/(p:ℝ) ≤ 2+V := by
  have vp := zero_lt_one.trans_le hv
  have sub : bin V a ⊆ Icc 1 ⌊exp V⌋₊ := by
    intro p hp
    obtain ⟨l,t⟩ := mem_Icc.mp (mem_filter.mp hp).1
    have bound : (a:ℝ) ≤ 64 := by exact_mod_cast ha
    exact mem_Icc.mpr ⟨l,t.trans (Nat.floor_mono (exp_le_exp.mpr
      (mul_le_of_le_one_right vp.le (by linarith only [bound]))))⟩
  exact (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by positivity).trans
    ((Rounding.harmonicCap vp).trans (by linarith))

private theorem tailCost (hv : 1 ≤ V) (good : ∀ b ∈ x, b ≤ 64) :
    ∑ y ∈ lists V x, 1/(y.prod:ℝ) ≤ (2+V)^x.length := by
  induction x with
  | nil => simp [lists]
  | cons b x ih =>
    have e (p : ℕ) (y : List ℕ) :
        1/((p::y).prod:ℝ) = 1/(p:ℝ) * (1/(y.prod:ℝ)) := by
      rw [List.prod_cons,Nat.cast_mul,div_mul_div_comm,one_mul]
    rw [sumLists,List.length_cons,pow_succ']
    simp only [e,← mul_sum,← sum_mul]
    exact mul_le_mul (reciprocal hv (good b (.head _)))
      (ih fun c hc => good c (.tail _ hc)) (sum_nonneg fun _ _ => by positivity) (by linarith only [hv])

private theorem topCut (vp : 0 < V) (hu : 0 < u) (a : ℕ) {m : ℕ} (hm : 0 < m) :
    ((bin V a).filter fun p => p*m ∈ Ioc 0 ⌊u⌋₊) = lead V a (u/m) := by
  unfold lead
  apply filter_congr
  intro p hp
  rw [mem_Ioc,Nat.le_floor_iff hu.le,Nat.cast_mul,le_div_iff₀ (Nat.cast_pos.mpr hm)]
  exact and_iff_right (Nat.mul_pos ((memBin vp).mp hp).1.pos hm)

private theorem classCut (vp : 0 < V) (hu : 0 < u) (a : ℕ) {m s : ℕ} (hm : 0 < m)
    (hs : ∀ p : ℕ, p*m ≡ r [MOD q] ↔ p ≡ s [MOD q]) :
    ((bin V a).filter fun p => p*m ∈ Marked.classSet q r u) =
      ((lead V a (u/m)).filter fun p => p ≡ s [MOD q]) := by
  rw [lead,filter_filter]
  apply filter_congr
  intro p hp
  rw [Marked.memClass hu.le,Nat.cast_mul,le_div_iff₀ (Nat.cast_pos.mpr hm),
    and_iff_right (Nat.mul_pos ((memBin vp).mp hp).1.pos hm),hs]

/-- Transfer the first-prime estimate without discarding repeated primes
or identifying different labelled tails of the same product. -/
theorem product {k : ℕ} {V u : ℝ} {x : List ℕ} (vp : 1 ≤ V) (h : First k V)
    (hx : x ∈ Switched.negativeSet) (hu : 0 < u) : switched k V x u := by
  obtain ⟨nx,len,good⟩ := profileSize (List.mem_toFinset.mp (mem_filter.mp hx).1)
  cases x with
  | nil => exact (nx rfl).elim
  | cons a x =>
    have v := zero_lt_one.trans_le vp
    have pos (y) (hy : y ∈ lists V x) : 0 < (y.prod:ℝ) :=
      Nat.cast_pos.mpr (prodPositive v hy)
    obtain ⟨la,ua⟩ := good a (.head _)
    choose! E control cost using fun y (hy : y ∈ lists V x) =>
      h a la ua (u/y.prod) (div_pos hu (pos y hy))
    refine ⟨fun q => ∑ y ∈ lists V x, E y q,?_,?_⟩
    · intro q hq
      refine ⟨sum_nonneg fun y hy => (control y hy q hq).1,?_⟩
      intro r hr
      rw [Marked.prior,Term.mass,splitCount,splitCount,Finset.sum_div,← sum_sub_distrib]
      apply (abs_sum_le_sum_abs ..).trans
      apply sum_le_sum
      intro y hy
      have unit := tailUnit v hq (fun b hb => (good b (.tail _ hb)).1) hy
      obtain ⟨s,hs,e⟩ := pullback unit hr
      have yp := prodPositive v hy
      rw [topCut v hu a yp,classCut v hu a yp e]
      exact (control y hy q hq).2 s hs
    simp only [mul_sum]
    rw [sum_comm]
    apply (sum_le_sum cost).trans
    have budget := (tailCost vp (x := x) (fun b hb => (good b (.tail _ hb)).2)).trans
      (pow_le_pow_right₀ (show 1 ≤ 2+V by linarith only [vp])
        (show x.length ≤ 17 by rw [List.length_cons] at len; omega))
    have ep : 0 ≤ pay V := by unfold pay; positivity
    have paid := mul_le_mul_of_nonneg_left budget (mul_nonneg ep hu.le)
    rw [mul_sum] at paid
    simpa only [div_eq_mul_inv,one_mul,mul_assoc] using paid

#print axioms product
end Gap287.G41.Short
