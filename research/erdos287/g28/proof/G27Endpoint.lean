import G27Inverse
import G27OneStep

/-! The maximum may be prescribed independently except for its own arithmetic
test and agreement with the assigned membership when it belongs to a row. -/
namespace Gap287.G27
open Finset

/-- The endpoint test. Only a largest prime power in [1,M] which divides M
can trigger this condition. Such a power exceeds the square root of M. -/
def endpointTest (M : ℕ) : Prop :=
  ∀ p i : ℕ, p.Prime → 0 < i → p^i ∣ M → M < p^(i+1) →
    ∃ G : Finset ℕ, M ∈ G ∧ (∀ n ∈ G, 2 ≤ n ∧ n ≤ M ∧ p^i ∣ n) ∧ ¬p^i ∣ (rs G).den

theorem needEndpoint {M : ℕ} {S : Finset ℕ} (last : M ∈ S)
    (bounds : ∀ n ∈ S, 2 ≤ n ∧ n ≤ M) (unit : rs S = 1) : endpointTest M := by
  intro p i hp hi hd _
  have skip : ¬p^i ∣ (rs S).den := by
    rw [unit, Rat.den_one]
    exact fun h => (one_lt_pow₀ hp.one_lt hi.ne').not_ge (Nat.le_of_dvd (by decide) h)
  refine ⟨S.filter (fun n => p^i ∣ n), mem_filter.mpr ⟨last,hd⟩, ?_,
    (powerRowLocal hp S).mp skip⟩
  intro n hn
  obtain ⟨a,b⟩ := mem_filter.mp hn
  exact ⟨(bounds n a).1, (bounds n a).2,b⟩

private theorem sameBase {p i t j n M : ℕ} (hp : p.Prime) (ht : t.Prime)
    (a : M.sqrt < p^i) (b : M.sqrt < t^j) (low : 2 ≤ n) (high : n ≤ M)
    (hd : p^i ∣ n) (hd' : t^j ∣ n) : p = t := by
  by_contra diff
  have le := Nat.le_of_dvd (show 0 < n by omega)
    ((Nat.coprime_pow_primes i j hp ht diff).mul_dvd_of_dvd_of_dvd hd hd')
  exact (Nat.lt_succ_sqrt' M).not_ge
    (by rw [sq]; exact (Nat.mul_le_mul a b).trans (le.trans high))

/-- Descend from the first already cleared power to p^i. All additions have
smaller p-adic order than any protected power of this base. -/
private theorem repairColumn {R : Finset ℕ} {M p i : ℕ} (r : ℚ)
    (rows : largeRows M.sqrt R) (hp : p.Prime) (hi : 0 < i) (big : M.sqrt < p^i)
    (safe : ∀ q ∈ R, ¬q ∣ r.den)
    (space : ∀ k, i ≤ k → p^k ∣ r.den → p^(k+1) < M) :
    ∃ C : Finset ℕ,
      (∀ n ∈ C, 2 ≤ n ∧ n < M ∧ p^i ∣ n ∧ ¬marked R n) ∧
      ¬ p^i ∣ (r + rs C).den := by
  by_cases hdiv : p^i ∣ r.den
  · have next := space i le_rfl hdiv
    have rise : p^i < p^(i+1) := pow_lt_pow_right₀ hp.one_lt (by omega)
    obtain ⟨A,hA,ha⟩ := repairColumn (i := i+1) r rows hp (by omega)
      (big.trans rise) safe (fun k hk => space k (by omega))
    obtain ⟨C,hC,hc⟩ := forceStep hp hi next ha
    have sep : Disjoint A C :=
      disjoint_left.mpr fun n hn hn' => (hC n hn').2.2.2 (hA n hn).2.2.1
    refine ⟨A ∪ C,?_,?_⟩
    · intro n hn
      rcases mem_union.mp hn with h | h
      · obtain ⟨lo,up,dv,free⟩ := hA n h
        exact ⟨lo,up,(pow_dvd_pow _ (by omega : i ≤ i+1)).trans dv,free⟩
      obtain ⟨lo,up,dv,exactly⟩ := hC n h
      refine ⟨lo,up,dv,?_⟩
      rintro ⟨q,hq,qd⟩
      obtain ⟨tall,t,j,ht,_,rfl⟩ := rows q hq
      have same := sameBase hp ht big tall lo up.le dv qd
      subst t
      have le : j ≤ i := le_of_not_gt (fun h => exactly ((pow_dvd_pow p h).trans qd))
      exact safe _ hq ((pow_dvd_pow p le).trans hdiv)
    · unfold rs
      rw [sum_union sep, ← add_assoc]
      exact hc
  exact ⟨∅,by simp,by simpa [rs] using hdiv⟩
termination_by M - p^i
decreasing_by omega

private theorem quietExtension {M : ℕ} {R F H : Finset ℕ}
    (rows : largeRows M.sqrt R) (ok : cancels R F)
    (sub : F ⊆ H) (same : ∀ n ∈ H, marked R n → n ∈ F) : cancels R H := by
  rw [rowwise rows] at ok ⊢
  intro q hq
  have eq : H.filter (fun n => q ∣ n) = F.filter (fun n => q ∣ n) := by
    ext n
    simp only [mem_filter]
    exact ⟨fun h => ⟨same n h.1 ⟨q,hq,h.2⟩,h.2⟩, fun h => ⟨sub h.1,h.2⟩⟩
  rw [eq]
  exact ok q hq

/-- Pick one large *exact* prime power of the prescribed maximum when it
is outside the initial grid. -/
theorem endpointPower {M : ℕ} (mp : 0 < M) (out : ¬ M ∣ Nat.lcmUpto M.sqrt) :
    ∃ p i : ℕ, p.Prime ∧ 0 < i ∧ M.sqrt < p^i ∧ p^i ∣ M ∧ ¬p^(i+1) ∣ M := by
  rw [← Nat.factorization_le_iff_dvd mp.ne' (Nat.lcmUpto_ne_zero _), Finsupp.le_def] at out
  push Not at out
  obtain ⟨p,h⟩ := out
  have pos : 0 < M.factorization p := (Nat.zero_le _).trans_lt h
  have hp : p.Prime := Nat.prime_of_mem_primeFactors
    (show p ∈ M.factorization.support from Finsupp.mem_support_iff.mpr pos.ne')
  refine ⟨p,M.factorization p,hp,pos,?_,Nat.ordProj_dvd M p,?_⟩
  · rw [Nat.factorization_lcmUpto _ hp] at h
    exact (Nat.log_lt_iff_lt_pow hp.one_lt (Nat.sqrt_pos.mpr mp).ne').mp h
  rw [hp.pow_dvd_iff_le_factorization mp.ne']
  omega


/-- The only new sites are in the extra row, outside the protected sites. -/
private def addsEnd (M q : ℕ) (R F H : Finset ℕ) : Prop :=
  F ⊆ H ∧ M ∈ H ∧ (∀ n ∈ H, n ∈ F ∨ (2 ≤ n ∧ n ≤ M ∧ q ∣ n ∧ ¬marked R n)) ∧
    ¬q ∣ (rs H).den

private theorem topEnd {M p i : ℕ} {R F : Finset ℕ}
    (rows : largeRows M.sqrt R) (sites : patternOn M R F)
    (hp : p.Prime) (hi : 0 < i) (tall : M.sqrt < p^i)
    (hd : p^i ∣ M) (top : M < p^(i+1)) (free : ¬marked R M)
    (gate : endpointTest M) : ∃ H, addsEnd M (p^i) R F H := by
  have avoid : ∀ n, 2 ≤ n → n ≤ M → p^i ∣ n → ¬marked R n := by
    rintro n a b dv ⟨q,hq,qd⟩
    obtain ⟨large,t,j,ht,_,rfl⟩ := rows q hq
    have same := sameBase hp ht tall large a b dv qd
    subst t
    have le : j ≤ i := by
      by_contra! lt
      exact top.not_ge ((Nat.le_of_dvd (by omega) ((pow_dvd_pow p lt).trans qd)).trans b)
    exact free ⟨_,hq,(pow_dvd_pow p le).trans hd⟩
  obtain ⟨G,last,inside,clear⟩ := gate p i hp hi hd top
  refine ⟨F ∪ G,subset_union_left,mem_union_right _ last,?_,?_⟩
  · intro n hn
    rcases mem_union.mp hn with h | h
    · exact .inl h
    obtain ⟨a,b,d⟩ := inside n h
    exact .inr ⟨a,b,d,avoid n a b d⟩
  have same : (F ∪ G).filter (fun n => p^i ∣ n) = G := by
    ext n
    rw [mem_filter,mem_union]
    refine ⟨fun h => h.1.resolve_left ?_, fun h => ⟨.inr h,(inside n h).2.2⟩⟩
    intro hn
    obtain ⟨a,b,c⟩ := sites n hn
    exact avoid n a b h.2 c
  apply (powerRowLocal hp _).mpr
  rw [same]
  exact clear

private theorem lowerEnd {M p i : ℕ} {R F : Finset ℕ}
    (rows : largeRows M.sqrt R) (sites : patternOn M R F) (ok : cancels R F)
    (hp : p.Prime) (hi : 0 < i) (tall : M.sqrt < p^i)
    (hd : p^i ∣ M) (below : p^(i+1) < M) (exactly : ¬p^(i+1) ∣ M)
    (free : ¬marked R M) : ∃ H, addsEnd M (p^i) R F H := by
  have om : 1 < M := (one_lt_pow₀ hp.one_lt (by omega : i+1 ≠ 0)).trans below
  have safe : cancels R (insert M F) := by
    apply quietExtension rows ok (subset_insert M F)
    intro n hn mark
    exact (mem_insert.mp hn).resolve_left (fun e => free (e ▸ mark))
  have space : ∀ k, i ≤ k → p^k ∣ (rs (insert M F)).den → p^(k+1) < M := by
    intro k hk dv
    rcases hk.eq_or_lt with rfl | hki
    · exact below
    obtain ⟨n,hn,hdn⟩ := denHit hp (by omega) dv
    have hnot : ¬p^k ∣ M := fun d => exactly ((pow_dvd_pow p hki).trans d)
    have belongs := (mem_insert.mp hn).resolve_left (fun e => hnot (e ▸ hdn))
    obtain ⟨a,b,q,hq,qd⟩ := sites n belongs
    obtain ⟨large,t,j,ht,_,rfl⟩ := rows q hq
    have same := sameBase hp ht (tall.trans_le (Nat.pow_le_pow_right hp.pos hki.le))
      large a b hdn qd
    subst t
    have lt : k < j := lt_of_not_ge (fun le => safe _ hq ((pow_dvd_pow p le).trans dv))
    have d := (pow_dvd_pow p lt).trans qd
    have upper := (Nat.le_of_dvd (by omega) d).trans b
    exact lt_of_le_of_ne upper (fun e => hnot ((pow_dvd_pow p (by omega : k ≤ k+1)).trans (dvd_of_eq e)))
  obtain ⟨C,hC,clear⟩ := repairColumn _ rows hp hi tall safe space
  have sep : Disjoint (insert M F) C := by
    apply disjoint_left.mpr
    intro n hn hc
    rcases mem_insert.mp hn with eq | hf
    · exact (hC n hc).2.1.ne eq
    exact (hC n hc).2.2.2 (sites n hf).2.2
  refine ⟨insert M F ∪ C,(subset_insert M F).trans subset_union_left,
    mem_union_left _ (mem_insert_self _ _), ?_, ?_⟩
  · intro n hn
    rcases mem_union.mp hn with h | h
    · rcases mem_insert.mp h with rfl | hf
      · exact .inr ⟨om,le_rfl,hd,free⟩
      exact .inl hf
    obtain ⟨a,b,c,d⟩ := hC n h
    exact .inr ⟨a,b.le,c,d⟩
  unfold rs
  rw [sum_union sep]
  exact clear


/-- Assemble the small-grid case and the case of one additional prime power.
The protected pattern is recovered unchanged in both. -/
private theorem finishEnd {M q : ℕ} {R F H : Finset ℕ}
    (big : 2^17000 ≤ M) (rows : shortRows M R) (sites : patternOn M R F)
    (ok : cancels R F) (last : M ∈ H) (sub : F ⊆ H)
    (tall : M.sqrt < q)
    (new : ∀ n ∈ H, n ∈ F ∨ (2 ≤ n ∧ n ≤ M ∧ q ∣ n ∧ ¬marked R n))
    (kind : (q = M ∧ M ∣ Nat.lcmUpto M.sqrt) ∨
      ((∃ p i : ℕ, p.Prime ∧ 0 < i ∧ q = p^i) ∧ ¬ q ∣ (rs H).den)) :
    ∃ S, realizes M R F S ∧ M ∈ S := by
  have hb : 6 ≤ M.sqrt := le_trans (by decide) (shortRoot big)
  have base := shortLarge big rows
  have same : ∀ n ∈ H, marked R n → n ∈ F := by
    intro n hn h
    exact (new n hn).resolve_right (fun b => b.2.2.2 h)
  have safe := quietExtension base ok sub same
  have room : rs H + 4 * (Nat.primeCounting M.sqrt:ℚ)/M.sqrt ≤ 1/2 := by
    refine (augmentedSize big (Nat.sqrt_le' M) (Nat.lt_succ_sqrt' M) tall ?_).le
    intro n hn
    rcases new n hn with it | it
    · obtain ⟨a,b,z,hz,zd⟩ := sites n it
      obtain ⟨cut,p,i,hp,hi,rfl⟩ := rows z hz
      exact ⟨a,b,.inr ⟨p,i,hp,hi,zd,cut⟩⟩
    exact ⟨it.1,it.2.1,.inl it.2.2.1⟩
  have need : ∃ T, R ⊆ T ∧ largeRows M.sqrt T ∧ onGridOrRow M.sqrt M T H ∧
      cancels T H := by
    rcases kind with ⟨rfl,grid⟩ | ⟨form,clear⟩
    · refine ⟨R,Subset.refl _,base,?_,safe⟩
      intro n hn
      rcases new n hn with it | it
      · obtain ⟨a,b,c⟩ := sites n it
        exact ⟨a,b,.inl c⟩
      obtain ⟨a,b,dv,_⟩ := it
      have eq := le_antisymm b (Nat.le_of_dvd (by omega) dv)
      exact ⟨a,b,.inr ⟨eq,eq ▸ grid⟩⟩
    refine ⟨insert q R,subset_insert _ _,?_,?_,?_⟩
    · intro z hz
      rcases mem_insert.mp hz with rfl | h
      · exact ⟨tall,form⟩
      exact base _ h
    · intro n hn
      rcases new n hn with it | it
      · obtain ⟨a,b,z,hz,d⟩ := sites n it
        exact ⟨a,b,.inl ⟨z,mem_insert_of_mem hz,d⟩⟩
      exact ⟨it.1,it.2.1,.inl ⟨q,mem_insert_self _ _,it.2.2.1⟩⟩
    intro z hz
    rcases mem_insert.mp hz with rfl | h
    · exact clear
    exact safe _ h
  obtain ⟨T,st,props,marks,good⟩ := need
  obtain ⟨S, ⟨two,rangeS,total,preserve⟩, inc⟩ :=
    extendPattern (fun _ => carryGrid hb (Nat.lt_succ_sqrt' M)) (fun _ => fillGrid hb)
      hb (Nat.sqrt_le' M) (Nat.lt_succ_sqrt' M) props marks room good
  refine ⟨S,⟨two,rangeS,total,?_⟩,inc last⟩
  rintro n ⟨z,hz,dv⟩
  exact (preserve n ⟨z,st hz,dv⟩).trans ⟨fun h => same n h ⟨z,hz,dv⟩,fun h => sub h⟩

/-- Exact image of lists with BOTH endpoints 2 and M. -/
theorem endpointProjection {M : ℕ} {R F : Finset ℕ}
    (big : 2^17000 ≤ M) (rows : shortRows M R) (sites : patternOn M R F) :
    (∃ S, realizes M R F S ∧ M ∈ S) ↔
      cancels R F ∧ (marked R M → M ∈ F) ∧ endpointTest M := by
  have base := shortLarge big rows
  constructor
  · rintro ⟨S,valid,last⟩
    exact ⟨necessaryRows base sites valid,fun h => (valid.2.2.2 M h).mp last,
      needEndpoint last valid.2.1 valid.2.2.1⟩
  rintro ⟨ok,agree,gate⟩
  by_cases mark : marked R M
  · obtain ⟨S,h⟩ := (shortProjection big rows sites).mpr ok
    exact ⟨S,h,(h.2.2.2 M mark).mpr (agree mark)⟩
  have mp : 1 < M := (one_lt_pow₀ (by decide : 1 < (2 : ℕ))
    (by decide : 17000 ≠ 0)).trans_le big
  by_cases grid : M ∣ Nat.lcmUpto M.sqrt
  · refine finishEnd big rows sites ok (mem_insert_self M F) (subset_insert _ _)
      (Nat.sqrt_lt_self mp) ?_ (.inl ⟨rfl,grid⟩)
    intro n hn
    rcases mem_insert.mp hn with rfl | h
    · exact .inr ⟨mp,le_rfl,dvd_rfl,mark⟩
    exact .inl h
  obtain ⟨p,i,hp,hi,tall,hd,exactly⟩ := endpointPower (Nat.zero_lt_of_lt mp) grid
  have existsH : ∃ H, addsEnd M (p^i) R F H := by
    rcases lt_or_ge M (p^(i+1)) with top | below
    · exact topEnd base sites hp hi tall hd top mark gate
    exact lowerEnd base sites ok hp hi tall hd
      (lt_of_le_of_ne below (fun e => exactly (dvd_of_eq e))) exactly mark
  obtain ⟨H,sub,last,new,cleared⟩ := existsH
  exact finishEnd big rows sites ok last sub tall new (.inr ⟨⟨p,i,hp,hi,rfl⟩,cleared⟩)

/-- Given ANY one list ending at M, the conditional endpoint test disappears.
Its first element and all of its other choices may be changed. -/
theorem atKnownMaximum {M : ℕ} {R F W : Finset ℕ}
    (big : 2^17000 ≤ M) (rows : shortRows M R) (sites : patternOn M R F)
    (last : M ∈ W) (bounds : ∀ n ∈ W, 2 ≤ n ∧ n ≤ M) (one : rs W = 1) :
    (∃ S, realizes M R F S ∧ M ∈ S) ↔ cancels R F ∧ (marked R M → M ∈ F) := by
  rw [endpointProjection big rows sites]
  exact ⟨fun h => ⟨h.1,h.2.1⟩, fun h => ⟨h.1,h.2,needEndpoint last bounds one⟩⟩

#print axioms needEndpoint
#print axioms endpointPower
#print axioms endpointProjection
#print axioms atKnownMaximum
end Gap287.G27
