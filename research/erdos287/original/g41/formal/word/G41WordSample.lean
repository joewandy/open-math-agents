import G41WordRecover
import G41WordRules
import G41Actual

/-! The matching expansion on actual arguments. The same conflict filter
is valid here because untested and partner labels have different roots. -/
noncomputable section
namespace Gap287.G41.Word
open Finset Rosser
open scoped Classical
set_option maxHeartbeats 2200000

variable {P S L : Finset ℕ} {s l : List ℕ} {u v : Bool} {D E : ℝ}
variable {a : Main.Data} {r i j p : ℕ} {A : Roots.Assignment}

theorem eachDivides (pr : Primes P) (y : ℕ) :
    (∏ p ∈ P, p) ∣ y ↔ ∀ p ∈ P, p ∣ y := by
  refine ⟨fun d _ h => (dvd_prod_of_mem (fun p => p) h).trans d,?_⟩
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P fresh ih =>
    have pp := pr p (mem_insert_self ..)
    have rest : Primes P := fun _ h => pr _ (mem_insert_of_mem h)
    have cp : Nat.Coprime p (∏ q ∈ P, q) := Nat.coprime_prod_right_iff.mpr fun q h =>
      (Nat.coprime_primes pp (rest q h)).mpr (fun e => fresh (e.symm ▸ h))
    intro h
    rw [prod_insert fresh]
    exact cp.mul_dvd_of_dvd_of_dvd (h p (mem_insert_self ..))
      (ih rest (fun q hq => h q (mem_insert_of_mem hq)))

theorem divisor (pr : Primes P) (h : s ∈ rules P u D) (y : ℕ) :
    word (hit y) s = if s.prod ∣ y then (-1:ℝ)^s.length else 0 := by
  rw [word,← List.prod_toFinset _ (unique h),product h]
  split
  next d =>
    have all := (eachDivides (primes pr h) y).mp d
    rw [prod_eq_one (f := hit y) (fun _ hp => if_pos (all _ hp)),mul_one]
  next d =>
    have ne := mt (eachDivides (primes pr h) y).mpr d
    push Not at ne
    obtain ⟨p,hp,d⟩ := ne
    rw [prod_eq_zero hp (show hit y p = 0 from if_neg d),mul_zero]

theorem partnerDivisor (sp : Primes S) (lp : Primes L) (dis : Disjoint S L)
    (hs : s ∈ rules S u D) (hl : l ∈ rules L v E) (y : ℕ) :
    word (hit y) s * word (hit y) l =
      if s.prod * l.prod ∣ y then sign s l else 0 := by
  have d := dis.mono (subset hs) (subset hl)
  have cp : Nat.Coprime s.prod l.prod := by
    rw [product hs,product hl]
    exact Nat.coprime_prod_left_iff.mpr fun p hp => Nat.coprime_prod_right_iff.mpr fun q hq =>
      (Nat.coprime_primes (primes sp hs p hp) (primes lp hl q hq)).mpr
        (fun eq => disjoint_left.mp d hp (eq.symm ▸ hq))
  have both : s.prod*l.prod ∣ y ↔ s.prod ∣ y ∧ l.prod ∣ y :=
    ⟨fun a => ⟨(dvd_mul_right ..).trans a,(dvd_mul_left ..).trans a⟩,
      fun a => cp.mul_dvd_of_dvd_of_dvd a.1 a.2⟩
  rw [divisor sp hs,divisor lp hl,sign,pow_add]
  by_cases left : s.prod ∣ y <;> by_cases right : l.prod ∣ y <;> simp [both,left,right]

theorem incompatible (g : Setup.Genuine a.b r) (ok : Roots.Valid a r i j A)
    (hj : j ∈ a.test.labels) (x : ℕ × ℕ) (hx : x ∈ A) (t : ℕ)
    (d : x.1 ∣ a.b.T j t) : ¬x.1 ∣ a.b.T x.2 t := by
  obtain ⟨hp,hl⟩ := ok.mem x hx
  obtain ⟨pp,high,_⟩ := blockSpec.mp hp
  have free : ¬x.1 ∣ a.b.D := by
    intro bad
    have low := ((g.primes pp).1.mp (g.fixed pp bad).1).1
    exact high.not_ge (Nat.le_floor low)
  intro other
  obtain ⟨hk,div,_⟩ := Setup.sizeFacts a.b.size
  rw [g.forms] at d other
  rw [g.modulus] at free
  obtain ⟨h,ne⟩ := mem_sdiff.mp hl
  have eq := Setup.separate hk div g.shifts g.initial free
    (mem_range.mp h) (mem_range.mp hj) other d
  exact ne (mem_insert_of_mem (mem_singleton.mpr eq))

theorem actualConflict (g : Setup.Genuine a.b r) (ok : Roots.Valid a r i j A)
    (hj : j ∈ a.test.labels) (t : ℕ)
    (hs : s ∈ rules (short (Setup.Z a.b.k) r a.v) u D)
    (clash : ¬Disjoint (A.image Prod.fst) s.toFinset) :
    Roots.actual a A t * word (hit (a.b.T j t)) s = 0 := by
  obtain ⟨p,hp,hs'⟩ := not_disjoint_iff.mp clash
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  rw [divisor (blockPrimes _ _ _ _) hs]
  split
  next d =>
    have dvd : x.1 ∣ s.prod := by
      rw [product hs]
      exact dvd_prod_of_mem (fun p => p) hs'
    have z : Roots.actual a A t = 0 :=
      prod_eq_zero hx (if_neg (incompatible g ok hj x hx t (dvd.trans d)))
    rw [z,zero_mul]
  exact mul_zero _

theorem sample (g : Setup.Genuine a.b r) (ok : Roots.Valid a r i j A)
    (hj : j ∈ a.test.labels) (t : ℕ) (u v : Bool) (D E z : ℝ) :
    let S := short (Setup.Z a.b.k) r a.v
    let L := long (Setup.Z a.b.k) r a.v z
    let y := a.b.T j t
    Roots.actual a A t * weight S u D (hit y) * weight L v E (hit y) =
    ∑ w ∈ pairs (A.image Prod.fst) S L u v D E,
      Roots.actual a A t * (if w.1.prod*w.2.prod ∣ y then sign w.1 w.2 else 0) := by
  dsimp only
  rw [weight,mul_sum,sum_mul,weight,pairs,sum_product,sum_filter]
  apply sum_congr rfl
  intro s hs
  split
  · rw [mul_sum]
    apply sum_congr rfl
    intro l hl
    rw [mul_assoc,partnerDivisor (blockPrimes _ _ _ _) (blockPrimes _ _ _ _)
      (separate ..) hs hl]
  next d =>
    rw [actualConflict g ok hj t hs d,zero_mul]

#print axioms eachDivides
#print axioms divisor
#print axioms partnerDivisor
#print axioms incompatible
#print axioms actualConflict
#print axioms sample
end Gap287.G41.Word
