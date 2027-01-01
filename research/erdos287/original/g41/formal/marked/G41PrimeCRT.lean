import G41RoundCRT

/-! Finite conditioning on one tested prime. The error hypothesis is only
for reduced classes at the final complete modulus. -/
noncomputable section
namespace Gap287.G41.Marked
open Finset
open scoped Classical
set_option maxHeartbeats 1900000

variable {p w a : ℕ} {P S s : Finset ℕ} {T : ℕ → ℕ}

def restricted (S : Finset ℕ) (T : ℕ → ℕ) (w a : ℕ) :=
  S.filter fun n => T n ≡ a [MOD w]

theorem unitLift {b : ℕ} (e : a ≡ b [MOD w]) (h : b.Coprime w) : a.Coprime w := by
  have m : a % w = b % w := e
  rw [Nat.coprime_comm,Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,m]
  rw [Nat.coprime_comm,Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec] at h
  exact h

theorem cutClass (cop : p.Coprime w) (ha : a.Coprime w)
    {u : ℕ} (hu : u < p) (hp : (T u).Coprime p)
    (mono : ∀ n x, T n ≡ T x [MOD p] ↔ n ≡ x [MOD p])
    (S : Finset ℕ) :
    ∃ b : ℕ, b.Coprime (p*w) ∧ b ≡ a [MOD w] ∧
      ((restricted S T w a).filter fun n => n%p=u) = restricted S T (p*w) b := by
  let b := Nat.chineseRemainder cop (T u) a
  refine ⟨b.val,Nat.coprime_mul_iff_right.mpr
    ⟨unitLift b.property.1 hp,unitLift b.property.2 ha⟩,b.property.2,?_⟩
  ext n
  have ep : T n ≡ b.val [MOD p] ↔ n%p=u := by
    have h : T n ≡ b.val [MOD p] ↔ T n ≡ T u [MOD p] :=
      ⟨fun e => e.trans b.property.1,fun e => e.trans b.property.1.symm⟩
    rw [h,mono,Nat.ModEq,Nat.mod_eq_of_lt hu]
  have ew : T n ≡ b.val [MOD w] ↔ T n ≡ a [MOD w] :=
    ⟨fun e => e.trans b.property.2,fun e => e.trans b.property.2.symm⟩
  simp only [restricted,mem_filter,← Nat.modEq_and_modEq_iff_modEq_mul cop,ep,ew]
  tauto

theorem splitWeighted (pp : p.Prime) (fresh : p ∉ P)
    (wgt : ℕ → ℝ) (f : ℕ → ℕ → ℝ) (r : ℕ → ℕ)
    (zero : ∀ n ∈ s, n%p = r p → wgt n = 0) :
    (∑ n ∈ s, wgt n * ∏ q ∈ insert p P, f q (n%q)) =
      ∑ x ∈ (range p).erase (r p), f p x *
        ∑ n ∈ s with n%p = x, wgt n * ∏ q ∈ P, f q (n%q) := by
  rw [← sum_fiberwise_of_maps_to (g := fun n => n%p) (s := s) (t := range p)
    (fun _ _ => mem_range.mpr (Nat.mod_lt _ pp.pos))]
  symm
  have sub : (range p).erase (r p) ⊆ range p := fun _ h => (mem_erase.mp h).2
  refine Eq.trans ?_ (sum_subset sub ?_)
  · apply sum_congr rfl
    intro x _
    rw [mul_sum]
    apply sum_congr rfl
    intro n hn
    rw [prod_insert fresh,(mem_filter.mp hn).2,mul_left_comm]
  intro x hx miss
  have e := of_not_not (fun ne => miss (mem_erase.mpr ⟨ne,hx⟩))
  apply sum_eq_zero
  intro n hn
  rw [zero n (mem_filter.mp hn).1 ((mem_filter.mp hn).2.trans e),zero_mul]

theorem splitExpected (pp : p.Prime) (cop : p.Coprime w) (fresh : p ∉ P)
    (L : ℝ) (f : ℕ → ℕ → ℝ) (r : ℕ → ℕ) :
    L/(w.totient:ℝ) * (∏ q ∈ insert p P, (∑ x ∈ (range q).erase (r q), f q x)/((q:ℝ)-1)) =
    ∑ x ∈ (range p).erase (r p), f p x * (L/((p*w).totient:ℝ) *
        (∏ q ∈ P, (∑ z ∈ (range q).erase (r q), f q z)/((q:ℝ)-1))) := by
  rw [prod_insert fresh,← sum_mul,Nat.totient_mul cop,Nat.totient_prime pp,
    Nat.cast_mul,Nat.cast_sub pp.pos,Nat.cast_one]
  simp only [div_eq_mul_inv,mul_inv]
  ring

def complete (P : Finset ℕ) (w : ℕ) := (∏ q ∈ P, q)*w

theorem splitModulus (fresh : p ∉ P) :
    complete (insert p P) w = complete P (p*w) := by
  rw [complete,complete,prod_insert fresh]
  ac_rfl

theorem weightedCRT (pr : ∀ p ∈ P, p.Prime) (cop : ∀ p ∈ P, p.Coprime w)
    (ha : a.Coprime w) (wgt : ℕ → ℝ) (f : ℕ → ℕ → ℝ) (r : ℕ → ℕ)
    (zero : ∀ p ∈ P, ∀ n ∈ S, n%p = r p → wgt n = 0)
    (reduced : ∀ p ∈ P, ∀ x ∈ (range p).erase (r p), (T x).Coprime p)
    (mono : ∀ p ∈ P, ∀ n x, T n ≡ T x [MOD p] ↔ n ≡ x [MOD p])
    (L E : ℝ) (estimate : ∀ z : ℕ, z.Coprime (complete P w) → z ≡ a [MOD w] →
      |(∑ n ∈ restricted S T (complete P w) z, wgt n) - L/((complete P w).totient:ℝ)| ≤ E) :
    |(∑ n ∈ restricted S T w a, wgt n * ∏ q ∈ P, f q (n%q)) -
      L/(w.totient:ℝ) * (∏ q ∈ P, (∑ x ∈ (range q).erase (r q), f q x)/((q:ℝ)-1))| ≤
      (∏ q ∈ P, ∑ x ∈ (range q).erase (r q), |f q x|) * E := by
  induction P using Finset.induction_on generalizing w a with
  | empty =>
    simp only [complete,prod_empty,one_mul,mul_one] at estimate ⊢
    exact estimate a ha (Nat.ModEq.refl a)
  | @insert p P fresh ih =>
    have pp := pr p (mem_insert_self ..)
    have cp := cop p (mem_insert_self ..)
    have rest : ∀ q ∈ P, Nat.Prime q := fun q h => pr q (mem_insert_of_mem h)
    have ok : ∀ q ∈ P, Nat.Coprime q (p*w) := fun q h =>
      Nat.coprime_mul_iff_right.mpr ⟨(Nat.coprime_primes (rest q h) pp).mpr
        (fun e => fresh (e ▸ h)),cop q (mem_insert_of_mem h)⟩
    rw [splitWeighted (s := restricted S T w a) pp fresh wgt f r (fun n hn => zero p (mem_insert_self ..) n
        (mem_filter.mp hn).1),splitExpected pp cp fresh,← sum_sub_distrib,prod_insert fresh,
        mul_assoc,sum_mul]
    apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum
    intro x hx
    obtain ⟨b,hb,eq,slice⟩ := cutClass cp ha (mem_range.mp (mem_erase.mp hx).2)
      (reduced p (mem_insert_self ..) x hx) (mono p (mem_insert_self ..)) S
    rw [slice,← mul_sub,abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply ih rest ok hb (fun q h => zero q (mem_insert_of_mem h))
      (fun q h => reduced q (mem_insert_of_mem h)) (fun q h => mono q (mem_insert_of_mem h))
    intro z hz compat
    rw [← splitModulus fresh] at hz ⊢
    exact estimate z hz ((compat.of_dvd (dvd_mul_left w p)).trans eq)

#print axioms unitLift
#print axioms cutClass
#print axioms splitWeighted
#print axioms splitExpected
#print axioms splitModulus
#print axioms weightedCRT
end Gap287.G41.Marked
