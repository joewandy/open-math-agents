import G28High

/-! The exact local condition for starting late. The conclusion for a
unit sum has a separate, explicit tail-filling hypothesis. -/
namespace Gap287.G28
open Finset G27

variable {p i K e M : ℕ} {F J : Finset ℕ}

def bottom (M p : ℕ) := p^(Nat.log p M.sqrt + 1)

def Seed (M p : ℕ) (F : Finset ℕ) : Prop :=
  M ∈ F ∧ (∀ n ∈ F, 2 ≤ n ∧ n ≤ M ∧ bottom M p ∣ n) ∧
  (rs F).den ∣ Nat.lcmUpto M.sqrt

private theorem oneBaseGrid (hp : p.Prime) (pos : 0 < M)
    (h : ∀ n ∈ F, 2 ≤ n ∧ n ≤ M ∧ bottom M p ∣ n)
    (den : ¬bottom M p ∣ (rs F).den) :
    (rs F).den ∣ Nat.lcmUpto M.sqrt := by
  rw [← Nat.factorization_le_iff_dvd (rs F).den_ne_zero (Nat.lcmUpto_ne_zero _),
    Finsupp.le_def]
  intro r
  by_contra! bad
  let j := (rs F).den.factorization r
  have hj : 0 < j := (Nat.zero_le _).trans_lt bad
  have hr : r.Prime := Nat.prime_of_mem_primeFactors
    (show r ∈ (rs F).den.factorization.support from Finsupp.mem_support_iff.mpr hj.ne')
  rw [Nat.factorization_lcmUpto _ hr] at bad
  have tall : M.sqrt < r^j :=
    (Nat.log_lt_iff_lt_pow hr.one_lt (Nat.sqrt_pos.mpr pos).ne').mp bad
  have dv : r^j ∣ (rs F).den := Nat.ordProj_dvd _ _
  by_cases eq : r = p
  · subst r
    exact den ((pow_dvd_pow p bad).trans dv)
  obtain ⟨n,hn,hit⟩ := denHit hr hj dv
  obtain ⟨lo,up,bd⟩ := h n hn
  have tall' : M.sqrt < bottom M p := Nat.lt_pow_succ_log_self hp.one_lt _
  have le := Nat.le_of_dvd (show 0 < n by omega)
    ((Nat.coprime_pow_primes j (Nat.log p M.sqrt + 1) hr hp eq).mul_dvd_of_dvd_of_dvd hit bd)
  exact (Nat.lt_succ_sqrt' M).not_ge
    (by rw [sq]; exact (Nat.mul_le_mul tall tall').trans (le.trans up))

theorem seedFromTop (hp : p.Prime) (two : 2 ≤ K)
    (tall : (K*p^e).sqrt < p^e)
    (last : K*p^e ∈ F) (sites : ∀ n ∈ F, 2 ≤ n ∧ n ≤ K*p^e ∧ p^e ∣ n)
    (clear : ¬p^e ∣ (rs F).den) :
    ∃ A, Seed (K*p^e) p A ∧ F ⊆ A ∧
      ∀ n ∈ A, n ∉ F → K*p^e ≤ 2*n ∧ ¬p^e ∣ n := by
  let M := K*p^e
  have pos : 0 < M := Nat.mul_pos (by omega) (pow_pos hp.pos _)
  have lt := (Nat.log_lt_iff_lt_pow hp.one_lt (Nat.sqrt_pos.mpr pos).ne').mpr tall
  obtain ⟨C,cc,den⟩ := highDigits hp (Nat.succ_pos _) lt two clear
  have sep : Disjoint F C :=
    disjoint_left.mpr fun n hf hc => (cc n hc).2.2.2 (sites n hf).2.2
  have bound : ∀ n ∈ F ∪ C, 2 ≤ n ∧ n ≤ M ∧ bottom M p ∣ n := by
    intro n hn
    rcases mem_union.mp hn with hit|hit
    · obtain ⟨low,up,h⟩ := sites n hit
      exact ⟨low,up,(pow_dvd_pow p lt).trans h⟩
    · obtain ⟨low,up,h,_⟩ := cc n hit
      have b : 2 ≤ bottom M p := Nat.one_lt_pow (Nat.succ_ne_zero _) hp.one_lt
      exact ⟨b.trans (Nat.le_of_dvd (by omega) h),up.le,h⟩
  have grid : (rs (F ∪ C)).den ∣ Nat.lcmUpto M.sqrt := by
    apply oneBaseGrid hp pos bound
    unfold rs
    rw [sum_union sep]
    exact den
  refine ⟨F ∪ C,⟨mem_union_left _ last,bound,grid⟩,subset_union_left,?_⟩
  intro n hn nf
  have h := cc n ((mem_union.mp hn).resolve_left nf)
  exact ⟨h.1,h.2.2.2⟩

theorem seedMask (hp : p.Prime) (he : 0 < e) (two : 2 ≤ K) (cut : K < p)
    (sub : J ⊆ Icc 1 K) (last : K ∈ J) (legal : p ∣ ∑ j ∈ J, K.factorial / j) :
    ∃ A, Seed (K*p^e) p A ∧ (∀ j, j*p^e ∈ A ↔ j ∈ J) ∧
         ∀ n ∈ A, n / p^e ∉ J → K*p^e ≤ 2*n := by
  let F := J.image (fun j => j*p^e)
  have tp := pow_pos hp.pos e
  have tall : (K*p^e).sqrt < p^e := Nat.sqrt_lt.mpr
    (Nat.mul_lt_mul_of_pos_right (cut.trans_le (Nat.le_self_pow he.ne' _)) tp)
  have top : K*p^e ∈ F := mem_image.mpr ⟨K,last,rfl⟩
  have sites : ∀ n ∈ F, 2 ≤ n ∧ n ≤ K*p^e ∧ p^e ∣ n := by
    intro n hn
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
    obtain ⟨lo,hi⟩ := mem_Icc.mp (sub hj)
    have h : 2 ≤ p^e := Nat.one_lt_pow he.ne' hp.one_lt
    exact ⟨h.trans (Nat.le_mul_of_pos_left _ lo),Nat.mul_le_mul_right _ hi,dvd_mul_left _ _⟩
  have clear : ¬ p^e ∣ (rs F).den := by
    have h : ∀ n ∈ F, p^e ∣ n → n / p^e ∣ K.factorial := by
      intro n hn _
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
      rw [Nat.mul_div_cancel _ tp]
      exact Nat.dvd_factorial (mem_Icc.mp (sub hj)).1 (mem_Icc.mp (sub hj)).2
    apply (topLocal hp he K.factorial_pos (mt hp.dvd_factorial.mp (not_le.mpr cut)) h).mpr
    have eq : F.filter (fun n => p^e ∣ n) = F :=
      filter_eq_self.mpr fun n hn => (sites n hn).2.2
    rw [eq]
    unfold F
    rw [sum_image (fun i _ j _ eq => Nat.eq_of_mul_eq_mul_right tp eq)]
    simpa only [Nat.mul_div_cancel _ tp] using legal
  obtain ⟨A,seed,inc,extra⟩ := seedFromTop hp two tall top sites clear
  refine ⟨A,seed,?_,?_⟩
  · intro j
    refine ⟨fun hj => ?_,fun hj => inc (mem_image.mpr ⟨j,hj,rfl⟩)⟩
    have mem : j*p^e ∈ F := by
      by_contra no
      exact (extra _ hj no).2 (dvd_mul_left _ _)
    obtain ⟨i,hi,eq⟩ := mem_image.mp mem
    exact Nat.eq_of_mul_eq_mul_right tp eq ▸ hi
  intro n hn no
  apply (extra _ hn ?_).1
  intro h
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  exact no (by rwa [Nat.mul_div_cancel _ tp])

#print axioms seedFromTop
#print axioms seedMask
end Gap287.G28
