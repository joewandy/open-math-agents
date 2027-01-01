import G41LogCells
import G41Reciprocal
import Mathlib.Data.List.Prime
import Mathlib.Data.Nat.Totient

/-! The measure on ordered distinct prime marks, optionally omitting one
reserved prime. We charge a collision once, when its head hits the tail.
The test can have either sign and need not be a function of the product. -/

noncomputable section
namespace Gap287.G41.Marks
open Finset Real LogSwap
set_option maxHeartbeats 2400000

variable {V : ℝ} {i p v : ℕ} {y t : List ℕ}

private def ε : ℝ := 1/10^32

private def mass (t : List ℕ) : ℝ := 1/(t.prod : ℝ)

private def weight (v : ℕ) (t : List ℕ) : ℝ :=
  if t.Nodup ∧ v ∉ t then 1/(Nat.totient t.prod : ℝ) else 0

private lemma small (h : PrimeMass.High V) : 5*PrimeMass.δ V ≤ 1/100 := by
  have vp := zero_lt_one.trans_le h.vp
  have a : (2:ℝ) ≤ V := by linarith only [h.guard,log_le_self vp.le]
  have b := pow_le_pow_left₀ (show (0:ℝ) ≤ 2 by norm_num) a 100
  rw [PrimeMass.δ,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [b]

private lemma primeSize (h : PrimeMass.High V) (lo : 80 ≤ i) (hp : p ∈ atom V i) :
    10^32 ≤ (p:ℝ)-1 := by
  have vp := zero_lt_one.trans_le h.vp
  obtain ⟨pp,l,_⟩ := (memAtom vp).mp hp
  have b : 80 ≤ point V p := (show (80:ℝ) ≤ i by exact_mod_cast lo).trans l
  rw [point,le_div_iff₀ vp] at b
  have pos : 0 < (p:ℝ) := by exact_mod_cast pp.pos
  have a : (10:ℝ)^33 ≤ p := by
    rw [← log_le_log_iff (by positivity) pos,log_pow]
    push_cast
    linarith only [h.guard,log_le_self vp.le,b,log_le_self (by norm_num : (0:ℝ) ≤ 10)]
  linarith only [a]

private lemma reciprocals {x : ℝ} (large : 10^32 ≤ x-1) :
    1/x ≤ ε ∧ |1/(x-1)-1/x| ≤ ε*(1/x) ∧ 1/(x-1) ≤ 2*(1/x) := by
  have yp : 0 < x-1 := by linarith only [large]
  have xp : 0 < x := by linarith only [yp]
  have ya : 1/(x-1) ≤ ε := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 10^32) large
  have xq : 1/x ≤ ε := (one_div_le_one_div_of_le yp (by linarith : x-1 ≤ x)).trans ya
  have e : 1/(x-1)-1/x = 1/(x-1)*(1/x) := by field_simp; ring
  have f := mul_le_mul_of_nonneg_right ya (by positivity : 0 ≤ 1/x)
  have g := mul_le_mul_of_nonneg_right (show ε ≤ 1 by unfold ε; norm_num)
    (by positivity : 0 ≤ 1/x)
  rw [e,abs_of_nonneg (by positivity)]
  exact ⟨xq,f,by linarith only [e,f,g]⟩

private lemma mass_cons (p : ℕ) (t : List ℕ) :
    mass (p::t) = 1/(p:ℝ)*mass t := by
  simp only [mass,List.prod_cons,Nat.cast_mul,div_mul_div_comm,one_mul]

private lemma weight_forbidden (bad : p ∈ insert v t.toFinset) :
    weight v (p::t) = 0 := by
  rw [weight,if_neg]
  rintro ⟨hp,hv⟩
  rcases mem_insert.mp bad with h|h
  · exact hv (List.mem_cons.mpr (Or.inl h.symm))
  exact (List.nodup_cons.mp hp).1 (List.mem_toFinset.mp h)

private lemma weight_allowed (hp : p.Prime) (pr : ∀ q ∈ t, Nat.Prime q)
    (good : p ∉ insert v t.toFinset) :
    weight v (p::t) = 1/((p:ℝ)-1)*weight v t := by
  have a : p ∉ t := fun h => good (mem_insert_of_mem (List.mem_toFinset.mpr h))
  have b : v ≠ p := fun e => good (mem_insert.mpr (.inl e.symm))
  have d : ¬p ∣ t.prod := hp.prime.not_dvd_prod fun q hq he =>
    a (((Nat.prime_dvd_prime_iff_eq hp (pr q hq)).mp he).symm ▸ hq)
  have c : p.Coprime t.prod := hp.coprime_iff_not_dvd.mpr d
  simp only [weight,List.nodup_cons,List.mem_cons,a,b,not_false_eq_true,true_and,false_or,
    List.prod_cons,Nat.totient_mul c,Nat.totient_prime hp,Nat.cast_mul,Nat.cast_sub hp.one_le,
    Nat.cast_one]
  split
  · rw [div_mul_div_comm,one_mul]
  · rw [mul_zero]

private lemma step (h : PrimeMass.High V) (lo : 80 ≤ i) (hp : p ∈ atom V i)
    (pr : ∀ q ∈ t, Nat.Prime q) (v : ℕ) :
    |weight v (p::t)-mass (p::t)| ≤
      1/(p:ℝ) * (2*|weight v t-mass t| + ε*mass t) +
        if p ∈ insert v t.toFinset then ε*mass t else 0 := by
  rw [mass_cons]
  have tm : 0 ≤ mass t := by unfold mass; positivity
  have ep : 0 ≤ ε := by unfold ε; norm_num
  have large := primeSize h lo hp
  obtain ⟨xq,diff,twice⟩ := reciprocals large
  by_cases bad : p ∈ insert v t.toFinset
  · rw [weight_forbidden bad,zero_sub,abs_neg,abs_of_nonneg (by positivity),if_pos bad]
    exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_right xq tm)
  have pp := ((memAtom (zero_lt_one.trans_le h.vp)).mp hp).1
  rw [weight_allowed pp pr bad,if_neg bad,add_zero]
  have e : 1/((p:ℝ)-1)*weight v t - 1/(p:ℝ)*mass t =
      1/((p:ℝ)-1)*(weight v t - mass t) + (1/((p:ℝ)-1)-1/(p:ℝ))*mass t := by ring
  have nn : 0 ≤ (p:ℝ)-1 := by linarith only [large]
  rw [e]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1/((p:ℝ)-1)),abs_mul,abs_of_nonneg tm]
  exact (add_le_add (mul_le_mul_of_nonneg_right twice (abs_nonneg _))
    (mul_le_mul_of_nonneg_right diff tm)).trans_eq (by ring)

private lemma entries (vp : 0 < V) (ht : t ∈ lists V y) :
    t.length = y.length ∧ ∀ q ∈ t, Nat.Prime q := by
  induction y generalizing t with
  | nil => simp only [lists,mem_singleton] at ht; simp [ht]
  | cons i y ih =>
    rw [lists] at ht
    obtain ⟨⟨p,s⟩,m,rfl⟩ := mem_image.mp ht
    obtain ⟨hp,hs⟩ := mem_product.mp m
    obtain ⟨len,pr⟩ := ih hs
    refine ⟨congrArg Nat.succ len,fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl|r
    · exact ((memAtom vp).mp hp).1
    exact pr q r

private lemma sum_cons (V : ℝ) (i : ℕ) (y : List ℕ) (f : List ℕ → ℝ) :
    ∑ t ∈ lists V (i::y), f t = ∑ t ∈ lists V y, ∑ p ∈ atom V i, f (p::t) := by
  have inj : Function.Injective (fun z : ℕ × List ℕ => z.1::z.2) := by
    intro s t e
    exact Prod.ext (List.cons.inj e).1 (List.cons.inj e).2
  rw [lists,sum_image inj.injOn,sum_product]
  exact sum_comm

private lemma headMass (h : PrimeMass.High V) (src : Input V (5*PrimeMass.δ V))
    (lo : 80 ≤ i) (hi : i < 340) : ∑ p ∈ atom V i, 1/(p:ℝ) ≤ 1 := by
  simpa only [sample,mul_one] using sampleMass (zero_lt_one.trans_le h.vp) src (small h) lo hi

private lemma total (h : PrimeMass.High V) (src : Input V (5*PrimeMass.δ V))
    (valid : ∀ i ∈ y, 80 ≤ i ∧ i < 340) : ∑ t ∈ lists V y, mass t ≤ 1 := by
  induction y with
  | nil => simp [lists,mass]
  | cons i y ih =>
    obtain ⟨lo,hi⟩ := valid i (.head _)
    rw [sum_cons]
    apply le_trans _ (ih fun j hj => valid j (.tail _ hj))
    apply sum_le_sum
    intro t _
    simp_rw [mass_cons]
    rw [← sum_mul]
    exact mul_le_of_le_one_left (by unfold mass; positivity) (headMass h src lo hi)

private lemma headError (h : PrimeMass.High V) (src : Input V (5*PrimeMass.δ V))
    (lo : 80 ≤ i) (hi : i < 340) (len : t.length ≤ 5) (pr : ∀ q ∈ t, Nat.Prime q) (v : ℕ) :
    ∑ p ∈ atom V i, |weight v (p::t)-mass (p::t)| ≤
      2*|weight v t-mass t| + (7*ε)*mass t := by
  have ep : 0 ≤ ε := by unfold ε; norm_num
  have tm : 0 ≤ mass t := by unfold mass; positivity
  have bd : ((insert v t.toFinset : Finset ℕ).card) ≤ 6 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ ((List.toFinset_card_le t).trans len))
  have cost : (∑ p ∈ atom V i, if p ∈ insert v t.toFinset then ε*mass t else 0) ≤
      6*(ε*mass t) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast (card_le_card (show (atom V i).filter (fun p => p ∈ insert v t.toFinset) ⊆
      insert v t.toFinset from fun _ hp => (mem_filter.mp hp).2)).trans bd
  apply (sum_le_sum fun p hp => step h lo hp pr v).trans
  rw [sum_add_distrib,← sum_mul]
  have e := mul_le_of_le_one_left (show 0 ≤ 2*|weight v t-mass t| + ε*mass t by positivity)
    (headMass h src lo hi)
  exact (add_le_add e cost).trans_eq (by ring)

private lemma totalError (h : PrimeMass.High V) (src : Input V (5*PrimeMass.δ V))
    (valid : ∀ i ∈ y, 80 ≤ i ∧ i < 340) (len : y.length ≤ 5) (v : ℕ) :
    ∑ t ∈ lists V y, |weight v t-mass t| ≤ 3^y.length*(7*ε) := by
  induction y with
  | nil => norm_num [lists,weight,mass,ε,Nat.totient_one]
  | cons i y ih =>
    obtain ⟨lo,hi⟩ := valid i (.head _)
    have tail : ∀ j ∈ y, 80 ≤ j ∧ j < 340 := fun j hj => valid j (.tail _ hj)
    have yl : y.length ≤ 5 := by simp only [List.length_cons] at len; omega
    have b (t) (ht : t ∈ lists V y) :
        ∑ p ∈ atom V i, |weight v (p::t)-mass (p::t)| ≤
          2*|weight v t-mass t| + (7*ε)*mass t := by
      obtain ⟨l,pr⟩ := entries (zero_lt_one.trans_le h.vp) ht
      exact headError h src lo hi (l.le.trans yl) pr v
    rw [sum_cons]
    apply (sum_le_sum b).trans
    rw [sum_add_distrib,← mul_sum,← mul_sum,List.length_cons,pow_succ]
    have ep : 0 ≤ 7*ε := by unfold ε; norm_num
    have e := mul_le_mul_of_nonneg_left (total h src tail) ep
    have u : 1 ≤ (3:ℝ)^y.length := one_le_pow₀ (by norm_num)
    have k := mul_le_mul_of_nonneg_right u ep
    linarith only [e,k,ih tail yl]

variable {a : Cells.Row} {f : List ℕ → ℝ}

/-- Discard repetitions and all tuples containing the single reserved prime. -/
theorem compareAvoid (v : ℕ) (h : PrimeMass.High V) (src : Input V (5*PrimeMass.δ V))
    (ha : a ∈ Cells.signedRows) (hy : y ∈ Price.pieces a.bins)
    (hf : ∀ t ∈ lists V y, |f t| ≤ 100) :
    |(∑ t ∈ (lists V y).filter (fun t => t.Nodup ∧ v ∉ t), 1/(Nat.totient t.prod : ℝ)*f t) -
      (∑ t ∈ lists V y, 1/(t.prod:ℝ)*f t)| ≤ 1/10^24 := by
  obtain ⟨valid,len,_⟩ := cellRange ha hy
  have eq : (∑ t ∈ (lists V y).filter (fun t => t.Nodup ∧ v ∉ t),
      1/(Nat.totient t.prod : ℝ)*f t) = ∑ t ∈ lists V y, weight v t*f t := by
    rw [sum_filter]
    exact sum_congr rfl fun t _ => by rw [weight,ite_mul,zero_mul]
  rw [eq,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ t ∈ lists V y, 100*|weight v t-mass t|)
  · apply sum_le_sum
    intro t ht
    rw [← sub_mul,abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (hf t ht) (abs_nonneg _)
  rw [← mul_sum]
  have cap : (3:ℝ)^y.length ≤ 3^5 := pow_le_pow_right₀ (by norm_num) len
  have e := (totalError h src valid len v).trans
    (mul_le_mul_of_nonneg_right cap (by unfold ε; norm_num))
  exact (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 100)).trans (by unfold ε; norm_num)

/-- Without a reservation, discard repetitions only. -/
theorem compare (h : PrimeMass.High V) (src : Input V (5*PrimeMass.δ V))
    (ha : a ∈ Cells.signedRows) (hy : y ∈ Price.pieces a.bins)
    (hf : ∀ t ∈ lists V y, |f t| ≤ 100) :
    |(∑ t ∈ (lists V y).filter List.Nodup, 1/(Nat.totient t.prod : ℝ)*f t) -
      (∑ t ∈ lists V y, 1/(t.prod:ℝ)*f t)| ≤ 1/10^24 := by
  have eq : (lists V y).filter (fun t => t.Nodup ∧ 0 ∉ t) =
      (lists V y).filter List.Nodup := by
    ext t
    simp only [mem_filter]
    exact ⟨fun z => ⟨z.1,z.2.1⟩,fun z => ⟨z.1,z.2,fun m =>
      ((entries (zero_lt_one.trans_le h.vp) z.1).2 0 m).ne_zero rfl⟩⟩
  rw [← eq]
  exact compareAvoid 0 h src ha hy hf

#print axioms compareAvoid
#print axioms compare
end Gap287.G41.Marks
