import G41SloanRows

/-! Keep the exact list, both endpoints, and the predicates of H2 on
one finite set. Only the direction from an exact cover to H2 is used. -/
namespace Gap287.G41.Exact
open Finset Strip29
set_option maxHeartbeats 2600000

structure Cover (A M : ℕ) (S : Finset ℕ) : Prop where
  first : 2 ≤ A
  left : A ∈ S
  right : M ∈ S
  sub : S ⊆ Icc A M
  hit : ∀ j : ℕ, A ≤ j → j+1 ≤ M → j ∈ S ∨ j+1 ∈ S
  one : mass S = 1

variable {A M p : ℕ} {S : Finset ℕ}

theorem Cover.subset (c : Cover A M S) : S ⊆ Icc 2 M :=
  fun _ h => Strip29.lift c.first (c.sub h)

theorem Cover.full (c : Cover A M S) : ∑ n ∈ S, L M / n = L M := by
  have h : (∑ n ∈ S, ((L M / n : ℕ) : ℝ)) = (L M : ℝ) * mass S := by
    unfold Gap287.mass
    rw [Finset.mul_sum]
    refine sum_congr rfl ?_
    intro n hn
    have u : 0 < n := lt_of_lt_of_le (by decide : 0 < 2) (mem_Icc.mp (c.subset hn)).1
    rw [mul_one_div, eq_div_iff (by positivity : (n:ℝ) ≠ 0), ← Nat.cast_mul,
      Nat.div_mul_cancel (show n ∣ L M from cdvd (c.subset hn))]
  rw [c.one, mul_one] at h
  exact_mod_cast h

/-- Apply exact cancellation at the first power. Higher powers may
occur and stay in the cofactor denominator. -/
theorem Cover.site (c : Cover A M S) {n : ℕ} (hn : n ∈ S)
    (hp : p.Prime) (hd : p ∣ n) : p ≤ cost (M/p) := by
  let K := M/p
  let D := (Icc 1 K).lcm id
  have dp : 0 < D := by
    apply Nat.pos_of_ne_zero
    apply Finset.lcm_ne_zero_iff.mpr
    exact fun j hj => Nat.ne_of_gt (mem_Icc.mp hj).1
  have win : M < p^1*(K+1) := by
    rw [pow_one, Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul hp.pos).mp (Nat.lt_succ_self K)
  have ip (i) (hi : i ∈ S) : 0 < i :=
    lt_of_lt_of_le (by decide : 0 < 2) (mem_Icc.mp (c.subset hi)).1
  have row (i) (hi : i ∈ S) (d : p^1 ∣ i) : i/p^1 ∈ Icc 1 K :=
    cofactor (ip i hi) (mem_Icc.mp (c.subset hi)).2 d win (pow_pos hp.pos _)
  have cm (i) (hi : i ∈ S) (d : p^1 ∣ i) : i/p^1 ∣ D :=
    dvd_lcm (s:=Icc 1 K) (f:=id) (row i hi d)
  have dv : p ∣ localSum S (p^1) D :=
    row_dvd c.one ip hp (by decide : 0 < 1) cm
  have pos : 0 < localSum S (p^1) D := by
    apply sum_pos _ ⟨n,mem_filter.mpr ⟨hn,by simpa using hd⟩⟩
    intro i hi
    obtain ⟨v,d⟩ := mem_filter.mp hi
    exact Nat.div_pos (Nat.le_of_dvd dp (cm i v d)) (mem_Icc.mp (row i v d)).1
  exact (Nat.le_of_dvd pos dv).trans (local_le hp c.subset win)

theorem Cover.candidate (c : Cover A M S) : Candidate A M S := by
  refine ⟨c.first,(mem_Icc.mp (c.sub c.left)).2,(integer_mass c.first).mp ?_,
    c.sub,c.hit,fun _ hn _ h => c.site hn h,?_⟩
  · exact c.one.symm.le.trans (sum_le_sum_of_subset_of_nonneg c.sub
      (fun i _ _ => by positivity))
  intro p hp _
  rw [c.full]
  exact cdvd (mem_filter.mp hp).1

theorem Cover.fails (c : Cover A M S) : ¬ G33.Safe M := by
  let s := S.orderEmbOfFin rfl
  have a : A < M := by
    have au := (mem_Icc.mp (c.sub c.left)).2
    by_contra! h
    have eq : S = {A} := by
      ext x
      rw [mem_singleton]
      exact ⟨fun hx => by have := mem_Icc.mp (c.sub hx); omega,fun hx => hx.symm ▸ c.left⟩
    have pos : (1:ℝ) < A := by exact_mod_cast c.first
    have unit := c.one
    rw [eq, Gap287.mass, sum_singleton] at unit
    exact (div_lt_self (by norm_num : (0:ℝ) < 1) pos).ne unit
  have hk : 2 ≤ S.card := one_lt_card.mpr ⟨A,c.left,M,c.right,a.ne⟩
  have mem (i) : s i ∈ S := S.orderEmbOfFin_mem rfl i
  have image : univ.image s = S := S.image_orderEmbOfFin_univ rfl
  have last : s ⟨S.card-1,by omega⟩ = M := by
    apply le_antisymm (mem_Icc.mp (c.sub (mem _))).2
    obtain ⟨i,_,e⟩ := mem_image.mp (image.symm ▸ c.right : M ∈ univ.image s)
    exact e.symm.le.trans (s.monotone (by apply Fin.le_def.mpr; dsimp; omega))
  have unit : (∑ i, 1 / (s i : ℝ)) = 1 := by
    have u := c.one
    unfold Gap287.mass at u
    rw [← image,sum_image s.injective.injOn] at u
    exact u
  intro safe
  obtain ⟨i,j,step,gap⟩ := safe hk s s.strictMono
    (c.first.trans (mem_Icc.mp (c.sub (mem _))).1) unit last
  have left := (mem_Icc.mp (c.sub (mem i))).1
  have right := (mem_Icc.mp (c.sub (mem j))).2
  have no (z) (hl : s i < z) (hu : z < s j) (hz : z ∈ S) : False := by
    rw [← image] at hz
    obtain ⟨r,_,rfl⟩ := mem_image.mp hz
    have l := s.strictMono.lt_iff_lt.mp hl
    have u := s.strictMono.lt_iff_lt.mp hu
    omega
  rcases c.hit (s i+1) (by omega) (by omega) with h|h
  · exact no _ (by omega) (by omega) h
  exact no _ (by omega) (by omega) h

theorem exists_cover (bad : ¬ G33.Safe M) : ∃ A S, Cover A M S := by
  unfold G33.Safe at bad
  push Not at bad
  obtain ⟨k,hk,s,mono,first,one,last,no⟩ := bad
  cases k with
  | zero => omega
  | succ k =>
    change s (Fin.last k) = M at last
    change 1 < s 0 at first
    let S := univ.image s
    have mem (i) : s i ∈ S := mem_image_of_mem _ (mem_univ i)
    refine ⟨s 0,S,first,mem _,last ▸ mem (Fin.last k),?_,?_,?_⟩
    · intro i hi
      obtain ⟨r,_,rfl⟩ := mem_image.mp hi
      exact mem_Icc.mpr ⟨mono.monotone (Fin.zero_le r),(mono.monotone (Fin.le_last r)).trans last.le⟩
    · intro z lo hi
      by_contra! u
      have holes (i) : s i ≠ z ∧ s i ≠ z+1 :=
        ⟨fun e => u.1 (e ▸ mem i),fun e => u.2 (e ▸ mem i)⟩
      have above (i : Fin (k+1)) : z+2 ≤ s i := by
        induction i using Fin.reverseInduction with
        | last => have := holes (Fin.last k); omega
        | cast i ih =>
          have h := no i.castSucc i.succ rfl
          have := holes i.castSucc
          omega
      have := above 0
      omega
    unfold S Gap287.mass
    rw [sum_image mono.injective.injOn,one]

theorem clear_safe (h : Clear M) : G33.Safe M := by
  by_contra bad
  obtain ⟨A,S,c⟩ := exists_cover bad
  exact h A S c.candidate

#print axioms Cover.full
#print axioms Cover.site
#print axioms Cover.candidate
#print axioms Cover.fails
#print axioms exists_cover
#print axioms clear_safe
end Gap287.G41.Exact
