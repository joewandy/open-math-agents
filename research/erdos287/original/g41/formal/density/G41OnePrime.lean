import G41Abel
import G41PrimeLists

/-! A half-open prime bin intersected with (l,r]. The lower edge
can itself be a prime, so the estimate pays for one endpoint. -/
noncomputable section
namespace Gap287.G41.PrimeMass
open Real Finset MeasureTheory Reverse Substitution
open scoped ENNReal Classical
set_option maxHeartbeats 2100000

variable {V l r u w : ℝ} {a : ℕ}

theorem covers {s : Finset ℕ} (up : 0 < u)
    (h : ∀ p ∈ s, p.Prime ∧ u ≤ (p:ℝ) ∧ (p:ℝ) ≤ w) :
    (s.card:ℝ) ≤ ((between u w).card:ℝ)+1 := by
  have sub : s ⊆ insert ⌊u⌋₊ (between u w) := by
    intro p hp
    obtain ⟨pm,pl,ph⟩ := h p hp
    rcases pl.eq_or_lt with e|e
    · exact mem_insert.mpr (Or.inl (by rw [e,Nat.floor_natCast]))
    exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨(Nat.floor_lt up.le).mpr e,Nat.le_floor ph⟩,pm⟩))
  exact_mod_cast (card_le_card sub).trans (card_insert_le ..)

theorem continuum (v : High V) (up : 0 < u) (uw : u ≤ w)
    (cut : V/32 ≤ log u) (sub : Set.Ioo u w ⊆ Set.Ioc l r ∩ physicalBin V a) :
    ENNReal.ofReal (∫ t in u..w, f0 t) ≤ productMass V [a] l r := by
  obtain ⟨d,_,p,_,_⟩ := integrand (r := w) up (uniform v cut).1.vp
  have c : ContinuousOn f0 (Set.Icc u w) :=
    fun _ h => (d _ h).continuousAt.continuousWithinAt
  have i : IntegrableOn f0 (Set.Ioc u w) volume := c.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have e : 0 ≤ᵐ[volume.restrict (Set.Ioc u w)] f0 :=
    Filter.Eventually.mono (ae_restrict_mem measurableSet_Ioc)
      (fun _ h => p _ (Set.Ioc_subset_Icc_self h))
  rw [intervalIntegral.integral_of_le uw,ofReal_integral_eq_lintegral_ofReal i e,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,productMass]
  apply le_trans _ (lintegral_mono_set (fun t ht => (sub ht).1 : Set.Ioo u w ⊆ Set.Ioc l r))
  apply le_of_eq
  exact setLIntegral_congr_fun measurableSet_Ioo fun t ht => by
    rw [Set.indicator_of_mem (sub ht).2]
    rfl

theorem onePrime (bv : BV.Input) (v : High V) : OnePrime V (4*δ V) := by
  intro a ha _ l r _ _
  let s := (bin V a).filter fun p : ℕ => (p:ℝ) ∈ Set.Ioc l r
  let A := exp (V*((a:ℝ)/68))
  let B := exp (V*((a+1:ℝ)/68))
  let u := max A l
  let w := min B r
  have vp := zero_lt_one.trans_le v.vp
  have pup := exp_pos (V*((a:ℝ)/68))
  have up : 0 < u := pup.trans_le (le_max_left _ _)
  have m (p) (h : p ∈ s) : p.Prime ∧ u ≤ (p:ℝ) ∧ (p:ℝ) ≤ w := by
    obtain ⟨hp,i⟩ := mem_filter.mp h
    obtain ⟨pr,hb⟩ := (memBin vp).mp hp
    rw [physicalInterval vp] at hb
    exact ⟨pr,max_le hb.1 i.1.le,le_min hb.2.le i.2⟩
  have sub : Set.Ioo u w ⊆ Set.Ioc l r ∩ physicalBin V a := by
    intro p h
    rw [physicalInterval vp]
    exact ⟨⟨(le_max_right _ _).trans_lt h.1,h.2.le.trans (min_le_right _ _)⟩,
      (le_max_left _ _).trans h.1.le,h.2.trans_le (min_le_left _ _)⟩
  have cut : V/32 ≤ log u := by
    apply le_trans _ (log_le_log pup (le_max_left _ _))
    rw [log_exp]
    have ap : 4 ≤ (a:ℝ) := by exact_mod_cast ha
    nlinarith only [vp,ap]
  by_cases es : s = ∅
  · change (s.card:ℝ≥0∞) ≤ _
    simp [es]
  obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr es
  obtain ⟨_,plo,phi⟩ := m p hp
  have uw := plo.trans phi
  have cmp := continuum v up uw cut sub
  have disc := (abs_le.mp (number bv v up uw cut)).2
  have core : 1 ≤ δ V * u := by
    rw [δ,one_div,inv_mul_eq_div]
    exact ample v up cut
  have dp : 0 ≤ δ V := by unfold δ;positivity
  have ch : (s.card:ℝ) ≤ (∫ t in u..w, f0 t) + 4*δ V*r := by
    have lt := mul_le_mul_of_nonneg_left (min_le_right B r) dp
    have positive := mul_le_mul_of_nonneg_left uw dp
    change δ V * w ≤ δ V * r at lt
    linarith only [core,disc,lt,positive,covers up m]
  have e := ENNReal.ofReal_le_ofReal ch
  rw [ENNReal.ofReal_natCast] at e
  exact e.trans ((ENNReal.ofReal_add_le ..).trans (add_le_add_left cmp _))

#print axioms covers
#print axioms continuum
#print axioms onePrime
end Gap287.G41.PrimeMass
