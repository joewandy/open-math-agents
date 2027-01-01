import G41Roots

/-! Fix one residue class for all labels, and identify its exact
image class and Euler totient after changing variables. -/
noncomputable section
namespace Gap287.G41.Setup
open Finset
set_option maxHeartbeats 1250000

variable {k v p u i r n : ℕ} {h : ℕ → ℕ}

theorem outside (hk : 10000 ≤ k) (pp : p.Prime) (free : ¬p ∣ D k h) : 2*k < p := by
  by_contra! low
  have hp : p ∈ small k := mem_filter.mpr ⟨mem_Icc.mpr ⟨pp.two_le,low⟩,pp⟩
  have d := dividesD (h := h) (mem_union_left _ hp)
  rw [level,if_pos low] at d
  exact free ((dvd_pow_self p (by omega : k ≠ 0)).trans d)

theorem admissible (hk : 10000 ≤ k) (div : 11 ∣ k) (ok : Partial k v k h)
    (a : Intercept k h u) (pp : p.Prime) :
    ∃ t, ∀ i < k, ¬ p ∣ form k h u i t := by
  by_cases fixed : p ∣ D k h
  · exact ⟨0,fun _ hi => atFixed ok a hi pp fixed 0⟩
  obtain ⟨f,_,choice⟩ := roots hk div ok a pp fixed
  have size : ((range k).image f).card < (range p).card := by
    apply card_image_le.trans_lt
    rw [card_range,card_range]
    have lt := outside hk pp fixed
    omega
  obtain ⟨t,ht,miss⟩ := exists_mem_notMem_of_card_lt_card size
  refine ⟨t,?_⟩
  intro i hi bad
  have eq := ((choice i hi).2 t).mp bad
  exact miss (mem_image.mpr ⟨i,mem_range.mpr hi,
    (eq.eq_of_lt_of_lt (mem_range.mp ht) (choice i hi).1).symm⟩)

structure Class (k v : ℕ) (h : ℕ → ℕ) (u r : ℕ) : Prop where
  lt : r < W k v
  avoids : ∀ i < k, (form k h u i r).Coprime (W k v)

theorem chooseClass (hk : 10000 ≤ k) (div : 11 ∣ k) (ok : Partial k v k h)
    (a : Intercept k h u) : ∃ r, Class k v h u r := by
  choose! f hf using fun p (hp : p ∈ wheel k v) =>
    admissible hk div ok a (wheelSpec.mp hp).1
  have nz : ∀ p ∈ wheel k v, (fun t => t) p ≠ 0 :=
    fun _ hp => (wheelSpec.mp hp).1.ne_zero
  have pw : (↑(wheel k v) : Set ℕ).Pairwise (Function.onFun Nat.Coprime (fun t => t)) :=
    fun p hp q hq ne => (Nat.coprime_primes (wheelSpec.mp hp).1 (wheelSpec.mp hq).1).mpr ne
  let t := Nat.chineseRemainderOfFinset f (fun s => s) (wheel k v) nz pw
  refine ⟨t.val,Nat.chineseRemainderOfFinset_lt_prod f _ nz pw,?_⟩
  intro i hi
  apply Nat.coprime_prod_right_iff.mpr
  intro p hp
  apply Nat.Coprime.symm
  apply (wheelSpec.mp hp).1.coprime_iff_not_dvd.mpr
  intro bad
  have eq := ((t.property p hp).mul_left (slope k h u i)).add_right (interceptAt k h u i)
  exact hf p hp i hi ((eq.dvd_iff (dvd_refl _)).mp bad)

theorem reduced (q : Class k v h u r) (hi : i < k) :
    (form k h u i r).Coprime (slope k h u i * W k v) := by
  rw [Nat.coprime_mul_iff_right]
  refine ⟨?_,q.avoids i hi⟩
  rw [form,Nat.add_comm,Nat.coprime_add_mul_left_left]
  exact (primitive ..).symm

theorem fixedClass (k v : ℕ) (h : ℕ → ℕ) (u i n r : ℕ) :
    form k h u i n ≡ form k h u i r [MOD slope k h u i * W k v] ↔
      n ≡ r [MOD W k v] := by
  have pos : 0 < slope k h u i :=
    Nat.div_pos (Nat.le_of_dvd (dPos k h) (Nat.gcd_dvd_left ..)) (coeffPos ..)
  exact ⟨fun e => Nat.ModEq.mul_left_cancel' pos.ne' (Nat.ModEq.add_right_cancel' _ e),
    fun e => (e.mul_left' _).add_right _⟩

/-- Extra powers of the primes already present in W contribute their entire size. -/
theorem totientRepeat {A w : ℕ} (support : ∀ p, p.Prime → p ∣ A → p ∣ w) :
    (A*w).totient = A * w.totient := by
  induction A using Nat.recOnMul generalizing w with
  | zero => simp
  | one => simp
  | prime p pp => exact Nat.totient_mul_of_prime_of_dvd pp (support p pp (dvd_refl _))
  | mul a b la lb =>
    rw [mul_assoc,la (fun p pp d => dvd_mul_of_dvd_right
      (support p pp (dvd_mul_of_dvd_left d b)) b),lb (fun p pp d =>
        support p pp (dvd_mul_of_dvd_right d a)),mul_assoc]

theorem totientFixed (size : k = 11 * 2^4079) (reserve : Reserved k v)
    (ok : Partial k v k h) (u i : ℕ) :
    (slope k h u i * W k v).totient = slope k h u i * (W k v).totient :=
  totientRepeat (fun _ pp d => divisorWheel size reserve ok pp (d.trans (slopeDvd ..)))

#print axioms outside
#print axioms admissible
#print axioms chooseClass
#print axioms reduced
#print axioms fixedClass
#print axioms totientRepeat
#print axioms totientFixed
end Gap287.G41.Setup
