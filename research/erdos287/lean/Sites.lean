import Agreement

/-!
Each site at an upper-half prime cofactor is the only occurrence of
that cofactor prime on a row. Synchronisation applies at every such
site, even when the site on the other row is out of range.
-/
namespace Gap287.G25
open Finset G24.Rigidity

variable {K D G H M p q r x y u v : ℕ} {T S I J : Finset ℕ}

def indices (S : Finset ℕ) (p : ℕ) : Finset ℕ :=
  (S.filter (fun n => p ∣ n)).image (fun n => n/p)

theorem site (hp : 0 < p) : r ∈ indices S p ↔ p*r ∈ S := by
  constructor
  · intro h
    obtain ⟨n,hn,e⟩ := mem_image.mp h
    obtain ⟨m,d⟩ := mem_filter.mp hn
    rwa [← e,Nat.mul_div_cancel' d]
  · intro h
    exact mem_image.mpr ⟨p*r,mem_filter.mpr ⟨h,dvd_mul_right _ _⟩,
      Nat.mul_div_cancel_left _ hp⟩

theorem projection (w : Test K D G H T) (hp : Base K D G H p)
    (unit : mass S = 1) (bounds : ∀ n ∈ S, 0 < n ∧ n ≤ M)
    (cap : M < (K+1)*p) (hit : x ∈ S) (dv : p ∣ x) :
    Legal K D p (indices S p) := by
  let L := S.filter (fun n => p ∣ n)
  have inside (n : ℕ) (hn : n ∈ L) : 1 ≤ n/p ∧ n/p ≤ K := by
    obtain ⟨m,d⟩ := mem_filter.mp hn
    obtain ⟨l,h⟩ := bounds n m
    exact ⟨(Nat.le_div_iff_mul_le hp.prime.pos).mpr (by
      rw [one_mul]; exact Nat.le_of_dvd l d),
      Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hp.prime.pos).mpr (h.trans_lt cap))⟩
  have inj : Set.InjOn (fun n => n/p) ↑L := by
    intro i hi j hj e
    change i/p = j/p at e
    rw [← Nat.div_mul_cancel (show p ∣ i from (mem_filter.mp hi).2),
        ← Nat.div_mul_cancel (show p ∣ j from (mem_filter.mp hj).2),e]
  refine ⟨?_,⟨x/p,mem_image.mpr ⟨x,mem_filter.mpr ⟨hit,dv⟩,rfl⟩⟩,?_⟩
  · intro i hi
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hi
    exact inside n hn
  · have clear (n : ℕ) (m : n ∈ S) (d : p^1 ∣ n) : n/p^1 ∣ D := by
      rw [pow_one] at d ⊢
      obtain ⟨l,h⟩ := inside n (mem_filter.mpr ⟨m,d⟩)
      exact w.cap.clears _ l h
    have z := row_dvd unit (fun n hn => (bounds n hn).1) hp.prime (by decide : 0 < 1) clear
    unfold total indices
    rw [sum_image inj]
    simpa only [pow_one] using z

theorem same_bit (w : Test K D G H T) (hp : Base K D G H p) (hq : Base K D G H q)
    (f : Legal K D p I) (s : Legal K D q J)
    (matchup : (G:ℤ) ∣ (p:ℤ)*u-(q:ℤ)*v)
    (room : H^3*(u+v) < G)
    (hr : r.Prime) (hi : K < 2*r) (lo : r ≤ K) (simple : ¬r ∣ D/r)
    (one : ¬r ∣ u) (two : ¬r ∣ v) : r ∈ I ↔ r ∈ J := by
  have bd : (H:ℤ)^3*(|(u:ℤ)|+|(v:ℤ)|) < (G:ℤ) := by
    rw [abs_of_nonneg (Int.natCast_nonneg _),abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast room
  obtain ⟨a,b,_,_,pa,qb,ab⟩ := agree w hp hq f s matchup bd
  have eq : a*v=b*u := by exact_mod_cast ab
  rw [bit w.cap.clears hr hi lo f.inside simple (upper_unit hp hr lo) pa,
      bit w.cap.clears hr hi lo s.inside simple (upper_unit hq hr lo) qb]
  apply not_congr
  constructor
  · intro h
    have div : r ∣ b*u := eq ▸ dvd_mul_of_dvd_left h v
    exact (hr.dvd_mul.mp div).resolve_right one
  · intro h
    have div : r ∣ a*v := eq.symm ▸ dvd_mul_of_dvd_left h u
    exact (hr.dvd_mul.mp div).resolve_right two

theorem sync (w : Test K D G H T) (hp : Base K D G H p) (hq : Base K D G H q)
    (unit : mass S = 1) (bounds : ∀ n ∈ S, 0 < n ∧ n ≤ M)
    (cp : M < (K+1)*p) (cq : M < (K+1)*q)
    (hx : x ∈ S) (dx : p ∣ x) (hy : y ∈ S) (dy : q ∣ y)
    (matchup : (G:ℤ) ∣ (p:ℤ)*u-(q:ℤ)*v) (room : H^3*(u+v) < G)
    (hr : r.Prime) (hi : K < 2*r) (lo : r ≤ K) (simple : ¬r ∣ D/r)
    (one : ¬r ∣ u) (two : ¬r ∣ v) : p*r ∈ S ↔ q*r ∈ S := by
  rw [← site hp.prime.pos,← site hq.prime.pos]
  exact same_bit w hp hq (projection w hp unit bounds cp hx dx)
    (projection w hq unit bounds cq hy dy) matchup room hr hi lo simple one two

theorem opposite (w : Test K D G H T) (hp : Base K D G H p) (hq : Base K D G H q)
    (unit : mass S = 1) (bounds : ∀ n ∈ S, 0 < n ∧ n ≤ M)
    (cp : M < (K+1)*p) (cq : M < (K+1)*q)
    (hx : x ∈ S) (dx : p ∣ x) (hy : y ∈ S) (dy : q ∣ y)
    (matchup : G ∣ p*u+q*v) (room : H^3*(u+v) < G)
    (pu : 0 < u) (pv : 0 < v) : False := by
  have m : (G:ℤ) ∣ (p:ℤ)*u-(q:ℤ)*(-(v:ℤ)) := by
    rw [mul_neg,sub_neg_eq_add]
    exact_mod_cast matchup
  have bd : (H:ℤ)^3*(|(u:ℤ)|+|-(v:ℤ)|) < (G:ℤ) := by
    rw [abs_neg,abs_of_nonneg (Int.natCast_nonneg _),abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast room
  obtain ⟨a,b,ha,hb,_,_,ab⟩ := agree w hp hq (projection w hp unit bounds cp hx dx)
    (projection w hq unit bounds cq hy dy) m bd
  rw [mul_neg] at ab
  have pos₁ : (0:ℤ) < a*(v:ℤ) := by positivity
  have pos₂ : (0:ℤ) < b*(u:ℤ) := by positivity
  omega

theorem matching_sites (w : Test K D G H T) (hp : Base K D G H p) (hq : Base K D G H q)
    (unit : mass S = 1) (bounds : ∀ n ∈ S, 0 < n ∧ n ≤ M)
    (cp : M < (K+1)*p) (cq : M < (K+1)*q)
    (hx : x ∈ S) (dx : p ∣ x) (hy : y ∈ S) (dy : q ∣ y)
    (res : (G:ℤ) ∣ (p:ℤ)-q) (room : H^3 < G)
    (hr : r.Prime) (hi : K < 2*r) (lo : r ≤ K) (simple : ¬r ∣ D/r) :
    p*r ∈ S ↔ q*r ∈ S := by
  have f := projection w hp unit bounds cp hx dx
  have s := projection w hq unit bounds cq hy dy
  obtain ⟨a,_,pa,qb⟩ := equal_value w hp hq f s res room
  rw [← site hp.prime.pos,← site hq.prime.pos,
    bit w.cap.clears hr hi lo f.inside simple (upper_unit hp hr lo) pa,
    bit w.cap.clears hr hi lo s.inside simple (upper_unit hq hr lo) qb]

theorem maximum (w : Test K D G H T) (hp : Base K D G H p) (hq : Base K D G H q)
    (unit : mass S = 1) (bounds : ∀ n ∈ S, 0 < n ∧ n ≤ q*K)
    (last : q*K ∈ S) (hk : K.Prime) (simple : ¬K ∣ D/K)
    (order : q < p) (same : G ∣ p-q) (size : H^3 < G)
    (hx : x ∈ S) (dx : p ∣ x) : False := by
  have m : (G:ℤ) ∣ (p:ℤ)-q := by
    rw [← Nat.cast_sub order.le]
    exact_mod_cast same
  have cq : q*K < (K+1)*q := by rw [Nat.succ_mul,mul_comm q]; exact Nat.lt_add_of_pos_right hq.prime.pos
  have cp := cq.trans_le (Nat.mul_le_mul_left _ order.le)
  have link : p*K ∈ S ↔ q*K ∈ S := matching_sites w hp hq unit bounds cp cq hx dx last
    (dvd_mul_right _ _) m size hk (by have := hk.pos; omega) le_rfl simple
  exact (Nat.mul_lt_mul_of_pos_right order hk.pos).not_ge (bounds _ (link.mpr last)).2

#print axioms site
#print axioms projection
#print axioms same_bit
#print axioms sync
#print axioms opposite
#print axioms matching_sites
#print axioms maximum
end Gap287.G25
