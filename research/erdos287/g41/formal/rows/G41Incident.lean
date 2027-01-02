import G41Coeffs

/-! Only the large primes incident to a label can enter its coefficient.
A second incident edge makes the divisibility by each difference strict. -/
namespace Gap287.G41.Setup
open Finset
set_option maxHeartbeats 1200000

variable {k v p u i j : ℕ} {h : ℕ → ℕ} {e : ℕ × ℕ}

def incident (k i : ℕ) := (edges k).filter fun e => e.1 = i ∨ e.2 = i

theorem incidentCount (k i : ℕ) : (incident k i).card ≤ k := by
  apply le_trans _ (card_range k).le
  apply card_le_card_of_injOn (fun e => if e.1 = i then e.2 else e.1)
  · intro e he
    obtain ⟨lt,lt'⟩ := memEdge.mp (mem_filter.mp he).1
    apply mem_range.mpr
    dsimp
    split <;> omega
  intro a ha b hb eq
  obtain ⟨ma,ia⟩ := mem_filter.mp ha
  obtain ⟨mb,ib⟩ := mem_filter.mp hb
  have la := (memEdge.mp ma).1
  have lb := (memEdge.mp mb).1
  dsimp at eq
  apply Prod.ext <;> split_ifs at eq <;> omega

theorem oriented (hi : i < k) (hj : j < k) (ne : i ≠ j) :
    (min i j,max i j) ∈ incident k i := by
  refine mem_filter.mpr ⟨incl hi hj ne,?_⟩
  dsimp
  omega

theorem modDiff (eq : h i ≡ h j [MOD p]) : p ∣ diff h (min i j,max i j) := by
  unfold diff
  rcases le_total i j with lt|gt
  · rw [min_eq_left lt,max_eq_right lt]
    by_cases cmp : h i ≤ h j
    · exact (Nat.modEq_iff_dvd' cmp).mp eq
    simp [Nat.sub_eq_zero_of_le (le_of_not_ge cmp)]
  · rw [min_eq_right gt,max_eq_left gt]
    by_cases cmp : h j ≤ h i
    · exact (Nat.modEq_iff_dvd' cmp).mp eq.symm
    simp [Nat.sub_eq_zero_of_le (le_of_not_ge cmp)]

theorem touching (ok : Partial k v k h) (a : Intercept k h u)
    (hi : i < k) (hp : p ∈ bigPrimes k h) (pi : p ∣ u+h i)
    (he : e ∈ edges k) (pd : p ∣ diff h e) : e ∈ incident k i := by
  obtain ⟨pp,above,_,pos⟩ := bigSpec hp
  obtain ⟨less,top⟩ := memEdge.mp he
  have divides := (dvd_pow_self p pos.ne').trans ((largeRule a hp).1 e he pd)
  have eq := Nat.ModEq.add_left_cancel' u ((Nat.modEq_zero_iff_dvd.mpr pi).trans
    (Nat.modEq_zero_iff_dvd.mpr divides).symm)
  by_cases same : i = e.1
  · exact mem_filter.mpr ⟨he,Or.inl same.symm⟩
  have edge := oriented hi (less.trans top) same
  have match' := (ok.separated p pp above e he pd).2.2 _ (mem_filter.mp edge).1 (modDiff eq)
  exact match' ▸ edge

theorem incidentBudget (hk : 10000 ≤ k) (div : 11 ∣ k) (ok : Partial k v k h)
    (i : ℕ) : 0 < ∏ e ∈ incident k i, diff h e ∧
    (∏ e ∈ incident k i, diff h e) ≤ k^(902*k^2) := by
  have bounds := fun e (he : e ∈ incident k i) => edgeBound hk div le_rfl ok (mem_filter.mp he).1
  refine ⟨prod_pos (fun e he => (bounds e he).1),?_⟩
  apply (prod_le_pow_card _ _ (k^(902*k)) fun e he => (bounds e he).2.2.le).trans
  apply le_trans (Nat.pow_le_pow_right (by positivity) (incidentCount k i))
  rw [← pow_mul,show 902*k*k = 902*k^2 by ring]

theorem coeffDivides (hk : 10000 ≤ k) (div : 11 ∣ k) (ok : Partial k v k h)
    (a : Intercept k h u) (hi : i < k) :
    c k h u i ∣ B k * ∏ e ∈ incident k i, diff h e := by
  have pos := coeffPos k h u i
  apply byPowers pos (Nat.mul_pos (smallPos _) (incidentBudget hk div ok i).1)
  intro p pp divides
  have pd : p ∣ D k h := divides.trans (Nat.gcd_dvd_left ..)
  have pi : p ∣ u + h i := divides.trans (Nat.gcd_dvd_right ..)
  have limit : ∀ m, ¬p^(m+1) ∣ u+h i → (c k h u i).factorization p ≤ m := by
    intro m miss
    by_contra! bad
    exact miss (((pp.pow_dvd_iff_le_factorization pos.ne').mpr bad).trans (Nat.gcd_dvd_right ..))
  rcases mem_union.mp (onD pp pd) with low|high
  · have bound := (limit _ (smallExponent ok a hi low).2).trans (valLt hi p).1.le
    exact dvd_mul_of_dvd_left ((pow_dvd_pow p bound).trans
      (dvd_prod_of_mem (fun p => p^(digits k p)) low)) _
  obtain ⟨e,he,de⟩ := edgeAt high
  have bound := limit _ ((largeRule a high).2 i hi)
  rw [bookOrder hk div ok high he de] at bound
  have large := (pp.pow_dvd_iff_le_factorization (edgeBound hk div le_rfl ok he).1.ne').mpr bound
  exact dvd_mul_of_dvd_right (large.trans
    (dvd_prod_of_mem (diff h) (touching ok a hi high pi he de))) _

theorem coeffBound (hk : 10000 ≤ k) (div : 11 ∣ k) (ok : Partial k v k h)
    (a : Intercept k h u) (hi : i < k) : c k h u i < k^(1000*k^2) := by
  have full := incidentBudget hk div ok i
  have ub := Nat.le_of_dvd (Nat.mul_pos (smallPos _) full.1) (coeffDivides hk div ok a hi)
  apply (ub.trans (Nat.mul_le_mul (smallBound (by omega : 2 ≤ k)) full.2)).trans_lt
  rw [← pow_add]
  exact Nat.pow_lt_pow_right (by omega) (by nlinarith)

theorem coeffIncident (hk : 10000 ≤ k) (div : 11 ∣ k) (ok : Partial k v k h)
    (a : Intercept k h u) (he : e ∈ incident k i) : diff h e ∣ c k h u i := by
  obtain ⟨member,ends⟩ := mem_filter.mp he
  obtain ⟨lt,rt⟩ := edgeBoth hk div ok a member
  rcases ends with l|r
  · exact l ▸ lt
  exact r ▸ rt

theorem coeffStrict (hk : 10000 ≤ k) (div : 11 ∣ k) (ok : Partial k v k h)
    (a : Intercept k h u) (hi : i < k) (he : e ∈ incident k i) :
    diff h e < c k h u i := by
  have weak := Nat.le_of_dvd (coeffPos ..) (coeffIncident hk div ok a he)
  apply lt_of_le_of_ne weak
  intro clash
  have extra : ({e.1,e.2} : Finset ℕ).card < (range k).card := by
    have eq := (memEdge.mp (mem_filter.mp he).1).1.ne
    simp [eq]
    omega
  obtain ⟨j,hj,nj⟩ := exists_mem_notMem_of_card_lt_card extra
  simp only [mem_insert,mem_singleton,not_or] at nj
  have side := (mem_filter.mp he).2
  have hf := oriented hi (mem_range.mp hj) (by omega)
  obtain ⟨p,pp,large,d⟩ := hasLarge hk div ok (mem_filter.mp hf).1
  have divides := d.trans (coeffIncident hk div ok a hf)
  rw [← clash] at divides
  have eq := (ok.separated p pp large _ (mem_filter.mp he).1 divides).2.2 _
    (mem_filter.mp hf).1 d
  have l := congrArg Prod.fst eq
  have r := congrArg Prod.snd eq
  dsimp at l r
  omega

#print axioms incidentCount
#print axioms oriented
#print axioms modDiff
#print axioms touching
#print axioms incidentBudget
#print axioms coeffDivides
#print axioms coeffBound
#print axioms coeffIncident
#print axioms coeffStrict
end Gap287.G41.Setup
