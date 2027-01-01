import G41CRT

/-! Divide out the precise common divisor of slope and intercept. Each prime of D
survives in every slope, so all the resulting linear forms are primitive. -/
namespace Gap287.G41.Setup
open Finset
set_option maxHeartbeats 1400000

variable {k v p u i j : ℕ} {h : ℕ → ℕ} {e : ℕ × ℕ}

def c (k : ℕ) (h : ℕ → ℕ) (u i : ℕ) := Nat.gcd (D k h) (u+h i)
def slope (k : ℕ) (h : ℕ → ℕ) (u i : ℕ) := D k h / c k h u i
def interceptAt (k : ℕ) (h : ℕ → ℕ) (u i : ℕ) := (u+h i) / c k h u i
def form (k : ℕ) (h : ℕ → ℕ) (u i n : ℕ) := slope k h u i * n + interceptAt k h u i

theorem coeffPos (k : ℕ) (h : ℕ → ℕ) (u i : ℕ) : 0 < c k h u i :=
  Nat.gcd_pos_of_pos_left _ (dPos k h)

theorem coeffSlope (k : ℕ) (h : ℕ → ℕ) (u i : ℕ) :
    c k h u i * slope k h u i = D k h := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)

theorem coeffForm (k : ℕ) (h : ℕ → ℕ) (u i n : ℕ) :
    c k h u i * form k h u i n = D k h*n + (u+h i) := by
  rw [form,Nat.mul_add,← Nat.mul_assoc,coeffSlope]
  exact congrArg (D k h*n + ·) (Nat.mul_div_cancel' (Nat.gcd_dvd_right ..))

theorem primitive (k : ℕ) (h : ℕ → ℕ) (u i : ℕ) :
    Nat.Coprime (slope k h u i) (interceptAt k h u i) :=
  Nat.coprime_div_gcd_div_gcd (coeffPos k h u i)

theorem smallExponent (ok : Partial k v k h) (a : Intercept k h u)
    (hi : i < k) (hp : p ∈ small k) :
    p^(valuation p i) ∣ c k h u i ∧ ¬p^(valuation p i+1) ∣ u + h i := by
  obtain ⟨hit,skip⟩ := lowDigit hp hi (ok.congruences i hi)
  obtain ⟨lo,top⟩ := valLt hi p
  have ub := lo.trans_le top
  have base := smallRule a hp
  have modD := dividesD (h := h) (mem_union_left (bigPrimes k h) hp)
  rw [level,if_pos (smallSpec hp).2] at modD
  refine ⟨Nat.dvd_gcd ((pow_dvd_pow _ ub.le).trans modD)
    (Nat.dvd_add ((pow_dvd_pow _ ub.le).trans base) hit),?_⟩
  exact fun full => skip ((Nat.dvd_add_iff_right ((pow_dvd_pow _ ub).trans base)).mpr full)

theorem missingDigit (ok : Partial k v k h) (a : Intercept k h u)
    (hi : i < k) (hp : p ∈ primes k h) : ¬ p^(level k h p) ∣ u+h i := by
  rcases mem_union.mp hp with s|b
  · obtain ⟨low,top⟩ := valLt hi p
    rw [level,if_pos (smallSpec s).2]
    exact fun d => (smallExponent ok a hi s).2 ((pow_dvd_pow p (low.trans_le top)).trans d)
  rw [level,if_neg (bigSpec b).2.1.not_ge]
  exact (largeRule a b).2 i hi

theorem slopePrime (ok : Partial k v k h) (a : Intercept k h u)
    (hi : i < k) (pp : p.Prime) (dvd : p ∣ D k h) :
    p ∣ slope k h u i ∧ ¬ p ∣ interceptAt k h u i := by
  have hp := onD pp dvd
  have cpos := coeffPos k h u i
  have cap := missingDigit ok a hi hp
  have small : (c k h u i).factorization p < level k h p := by
    by_contra! bad
    exact cap (((pp.pow_dvd_iff_le_factorization cpos.ne').mpr bad).trans
      (Nat.gcd_dvd_right ..))
  have big := (pp.pow_dvd_iff_le_factorization (dPos k h).ne').mp (dividesD hp)
  have cp : c k h u i ∣ D k h := Nat.gcd_dvd_left ..
  have pos : 0 < slope k h u i :=
    Nat.div_pos (Nat.le_of_dvd (dPos k h) cp) cpos
  have step : 1 ≤ (slope k h u i).factorization p := by
    rw [slope,Nat.factorization_div cp,Finsupp.tsub_apply]
    omega
  have d : p ∣ slope k h u i := by
    simpa only [pow_one] using (pp.pow_dvd_iff_le_factorization pos.ne').mpr step
  refine ⟨d,fun hd => pp.not_dvd_one ?_⟩
  rw [← (primitive k h u i).gcd_eq_one]
  exact Nat.dvd_gcd d hd

theorem edgePart (hk : 10000 ≤ k) (div : 11 ∣ k) (ok : Partial k v k h)
    (a : Intercept k h u) (he : e ∈ edges k) (pp : p.Prime) (d : p ∣ diff h e) :
    p^((diff h e).factorization p) ∣ D k h ∧
    p^((diff h e).factorization p) ∣ u+h e.1 ∧
    p^((diff h e).factorization p) ∣ u+h e.2 := by
  rcases le_or_gt p (2*k) with low|high
  · have hp : p ∈ small k := mem_filter.mpr ⟨mem_Icc.mpr ⟨pp.two_le,low⟩,pp⟩
    have modD := dividesD (h := h) (mem_union_left (bigPrimes k h) hp)
    rw [level,if_pos low] at modD
    obtain ⟨exp,dl,dr⟩ := smallPower hk ok he hp (Nat.ordProj_dvd _ _)
    have bound := valLt ((memEdge.mp he).1.trans (memEdge.mp he).2) p
    have fit := exp.trans (bound.1.le.trans bound.2)
    have part := (pow_dvd_pow p fit).trans (smallRule a hp)
    exact ⟨(pow_dvd_pow p fit).trans modD,Nat.dvd_add part dl,Nat.dvd_add part dr⟩
  have hp := bigOn hk div ok pp high he d
  have modD := dividesD (mem_union_right (small k) hp)
  rw [level,if_neg high.not_ge] at modD
  have l := (largeRule a hp).1 e he d
  have eq := bookOrder hk div ok hp he d
  rw [eq] at l modD
  have lt := (edgeBound hk div le_rfl ok he).1
  have congr := (Nat.modEq_iff_dvd' (Nat.le_of_lt (Nat.lt_of_sub_pos lt))).mpr
    (show p^((diff h e).factorization p) ∣ h e.2-h e.1 from Nat.ordProj_dvd _ _)
  exact ⟨(pow_dvd_pow p (Nat.le_succ _)).trans modD,l,
    ((congr.add_left u).dvd_iff (dvd_refl _)).mp l⟩

theorem edgeBoth (hk : 10000 ≤ k) (div : 11 ∣ k) (ok : Partial k v k h)
    (a : Intercept k h u) (he : e ∈ edges k) :
    diff h e ∣ c k h u e.1 ∧ diff h e ∣ c k h u e.2 := by
  have pos := (edgeBound hk div le_rfl ok he).1
  constructor
  · apply byPowers pos (coeffPos ..)
    intro p pp d
    have q := edgePart hk div ok a he pp d
    exact Nat.dvd_gcd q.1 q.2.1
  apply byPowers pos (coeffPos ..)
  intro p pp d
  have q := edgePart hk div ok a he pp d
  exact Nat.dvd_gcd q.1 q.2.2

#print axioms coeffPos
#print axioms coeffSlope
#print axioms coeffForm
#print axioms primitive
#print axioms smallExponent
#print axioms missingDigit
#print axioms slopePrime
#print axioms edgePart
#print axioms edgeBoth
end Gap287.G41.Setup
