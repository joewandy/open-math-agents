import G41Sloan
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity.Basic

/-! Adapted from Sloan day 29. Reuse the H2 definitions already matched to the receipt. -/
namespace Strip29
open Finset
lemma cdvd {B n : ℕ} (hn : n ∈ Icc 2 B) : n ∣ ((Icc 2 B).lcm id) :=
  dvd_lcm (s := Icc 2 B) (f := id) hn

lemma off {B p n : ℕ} (hp : p ∈ ((Icc 2 B).filter Nat.Prime)) (hn : n ∈ Icc 2 B)
    (no : ¬ p ∣ n) : p ∣ ((Icc 2 B).lcm id) / n := by
  obtain ⟨pi,pp⟩ := mem_filter.mp hp
  have t : p ∣ n * (((Icc 2 B).lcm id) / n) := by
    rw [Nat.mul_div_cancel' (cdvd hn)]
    exact cdvd pi
  exact (pp.dvd_mul.mp t).resolve_left no

lemma lift {A B : ℕ} (ha : 2 ≤ A) : Icc A B ⊆ Icc 2 B :=
  fun _ hn => mem_Icc.mpr ⟨ha.trans (mem_Icc.mp hn).1,(mem_Icc.mp hn).2⟩

lemma harm (x b : ℕ) (hx : 1 ≤ x) (hxb : x ≤ b) :
    (∑ n ∈ Ioc x b, 1 / (n : ℝ)) ≤ Real.log b - Real.log x := by
  induction b, hxb using Nat.le_induction with
  | base => simp
  | succ b h ih =>
    have hb : 0 < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
    have hp : 0 < (b : ℝ)+1 := by positivity
    have hq := Real.log_le_sub_one_of_pos (div_pos hb hp)
    rw [Real.log_div hb.ne' hp.ne'] at hq
    have id : (b : ℝ)/(b+1) - 1 = - (1/(b+1 : ℝ)) := by field_simp; ring
    rw [id] at hq
    rw [show Ioc x (b+1) = insert (b+1) (Ioc x b) by
      ext i; simp only [mem_insert, mem_Ioc]; omega, sum_insert (by simp),Nat.cast_add_one]
    linarith

lemma avoid_prod (p : ℕ) (hp : Nat.Prime p) (F : Finset ℕ)
    (he : ∀ i ∈ F, ¬ p ∣ i) : ¬ p ∣ ∏ i ∈ F, i := by
  induction F using Finset.induction_on with
  | empty => simpa using hp.not_dvd_one
  | @insert x t hx ih =>
    rw [Finset.prod_insert hx]
    intro h
    exact (hp.dvd_mul.mp h).elim (he x (by simp))
      (ih fun i hi => he i (mem_insert_of_mem hi))

lemma integer_mass {A B : ℕ} (ha : 2 ≤ A) :
    1 ≤ (∑ n ∈ Icc A B, 1 / (n : ℝ)) ↔
    (Icc 2 B).lcm id ≤ (∑ n ∈ Icc A B, (Icc 2 B).lcm id / n) := by
  let D := (Icc 2 B).lcm id
  have dp : 0 < D := by
    apply Nat.pos_of_ne_zero
    apply Finset.lcm_ne_zero_iff.mpr
    intro j hj
    exact Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) (mem_Icc.mp hj).1)
  have hd : 0 < (D : ℝ) := by exact_mod_cast dp
  have he : (∑ n ∈ Icc A B, ((D / n : ℕ) : ℝ)) =
      (D : ℝ) * (∑ n ∈ Icc A B, 1 / (n : ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    have hn2 := lift ha hn
    have hn0 : 0 < n := lt_of_lt_of_le (by decide : 0 < 2) (mem_Icc.mp hn2).1
    have hnR : (n : ℝ) ≠ 0 := by positivity
    rw [mul_one_div, eq_div_iff hnR, ← Nat.cast_mul, Nat.div_mul_cancel (show n ∣ D from cdvd hn2)]
  rw [← mul_le_mul_iff_right₀ hd, mul_one, ← he]
  exact_mod_cast (Iff.rfl : D ≤ (∑ n ∈ Icc A B, D / n) ↔ D ≤ (∑ n ∈ Icc A B, D / n))

lemma inside {A B x : ℕ} (mass : 1 ≤ ∑ n ∈ Icc A B, 1 / (n : ℝ))
    (tail : (∑ n ∈ Ioc x B, 1 / (n : ℝ)) < 1) : A ≤ x := by
  by_contra no
  have sub : Icc A B ⊆ Ioc x B := fun n hn => mem_Ioc.mpr
    ⟨lt_of_lt_of_le (Nat.lt_of_not_ge no) (mem_Icc.mp hn).1,(mem_Icc.mp hn).2⟩
  have hle := sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => 1 / (n : ℝ))
    sub (by intros; exact div_nonneg zero_le_one (Nat.cast_nonneg _))
  exact (not_lt_of_ge (mass.trans hle)) tail
end Strip29
namespace Strip29
open Finset
variable {A M p r n x : ℕ} {S : Finset ℕ}
theorem Candidate.subset (c : Candidate A M S) : S ⊆ Icc 2 M := fun _ h => lift c.left (c.sub h)
theorem Candidate.rows (c : Candidate A M S) (hp : p.Prime) (le : p ≤ M) :
    p ∣ ∑ i ∈ S, L M / i := by
  have pin : p ∈ (Icc 2 M).filter Nat.Prime :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,le⟩,hp⟩
  by_cases active : p ≤ cost (M/p)
  · exact c.test p pin active
  apply dvd_sum
  exact fun i hi => off pin (c.subset hi) (fun h => active (c.keep i hi p hp h))

theorem tail_small (h : (M:ℝ) < x * Real.exp 1) (r : x+1 ≤ M) :
    (∑ n ∈ Ioc x M, 1 / (n:ℝ)) < 1 := by
  have pos : 0 < (x:ℝ) := by
    by_contra! no
    exact (not_lt_of_ge ((mul_nonpos_of_nonpos_of_nonneg no (Real.exp_pos 1).le).trans
      (Nat.cast_nonneg M))) h
  have mp : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  refine lt_of_le_of_lt (harm x M (by exact_mod_cast pos) (by omega)) ?_
  rw [← Real.log_div mp.ne' pos.ne',Real.log_lt_iff_lt_exp (div_pos mp pos),
    div_lt_iff₀ pos,mul_comm]
  exact h

theorem Candidate.cross (c : Candidate A M S) (h : (M:ℝ) < x * Real.exp 1) (r : x+1 ≤ M) :
    x ∈ S ∨ x+1 ∈ S :=
  c.hit x (inside ((integer_mass c.left).mpr c.mass) (tail_small h r)) r

theorem power_unit (hp : p.Prime) (ll : p^r ∣ L M) (high : M < p^(r+1)) :
    ¬ p ∣ L M / p^r := by
  let F := (Icc 1 M).filter (fun n => ¬p ∣ n)
  let R := ∏ i ∈ F, i
  have unit : ¬p ∣ R := avoid_prod p hp F fun i hi => (mem_filter.mp hi).2
  have all : L M ∣ p^r * R := by
    apply Finset.lcm_dvd
    intro i hi
    change i ∣ _
    obtain ⟨li,ui⟩ := mem_Icc.mp hi
    obtain ⟨e,j,ej,hj⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show i ≠ 0 by omega) p hp.ne_one
    have jpos : 0 < j := Nat.pos_of_ne_zero (by rintro rfl; simp at hj; omega)
    have jl : j ≤ i := by rw [hj]; exact Nat.le_mul_of_pos_left _ (pow_pos hp.pos _)
    have u : p^e ≤ i := by rw [hj]; exact Nat.le_mul_of_pos_right _ jpos
    have el : e ≤ r := by
      by_contra! bad
      exact high.not_ge ((Nat.pow_le_pow_right hp.pos (show r+1 ≤ e by omega)).trans (u.trans ui))
    have jF : j ∈ F := mem_filter.mpr ⟨mem_Icc.mpr ⟨jpos,jl.trans ui⟩,ej⟩
    rw [hj]
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow _ el) (dvd_prod_of_mem (fun i => i) jF)
  intro h
  apply unit
  apply Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos r)
  apply dvd_trans _ all
  conv_rhs => rw [← Nat.mul_div_cancel' ll]
  exact Nat.mul_dvd_mul_left _ h

theorem skip_power (hp : p.Prime) (low : p^r ∣ L M) (hn : n ∈ Icc 2 M)
    (no : ¬p^r ∣ n) : p ∣ L M / n := by
  by_contra h
  apply no
  apply ((hp.coprime_iff_not_dvd.mpr h).pow_left r).dvd_of_dvd_mul_right
  rw [Nat.mul_div_cancel' (show n ∣ L M from cdvd hn)]
  exact low

end Strip29

/- The exact restriction to multiples of the largest power. This local
   normalization works in both directions and requires no real unit sum. -/
namespace Strip29
open Finset
variable {A M p r D K n : ℕ} {S : Finset ℕ}

def localSum (S : Finset ℕ) (t D : ℕ) :=
  ∑ i ∈ S with t ∣ i, D / (i/t)

theorem cofactor {i : ℕ} (pos : 0 < i) (hi : i ≤ M)
    (div : p^r ∣ i) (win : M < p^r*(K+1)) (tp : 0 < p^r) :
    i/p^r ∈ Icc 1 K := by
  refine mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd pos div) tp,?_⟩
  have h := (Nat.div_lt_iff_lt_mul tp).mpr (show i < (K+1)*p^r by rw [mul_comm]; exact hi.trans_lt win)
  exact Nat.le_of_lt_succ h

theorem power_row (hp : p.Prime) (ll : p^r ∣ L M)
    (win : M < p^r*(K+1)) (short : K < p)
    (cm : ∀ j ∈ Icc 1 K, j ∣ D) (unit : ¬p ∣ D) (sub : S ⊆ Icc 2 M) :
    p ∣ (∑ i ∈ S, L M / i) ↔ p ∣ localSum S (p^r) D := by
  have bound : M < p^(r+1) := by
    rw [pow_succ]
    exact win.trans_le (Nat.mul_le_mul_left _ short)
  have cop := power_unit hp ll bound
  let T := S.filter (fun i => p^r ∣ i)
  have others : p ∣ ∑ i ∈ S with ¬ p^r ∣ i, L M / i := by
    apply dvd_sum
    intro i h
    obtain ⟨hs,hn⟩ := mem_filter.mp h
    exact skip_power hp ll (sub hs) hn
  have only : p ∣ (∑ i ∈ S, L M / i) ↔ p ∣ ∑ i ∈ T, L M / i := by
    rw [← sum_filter_add_sum_filter_not S (fun i => p^r ∣ i) (fun i => L M / i)]
    exact (Nat.dvd_add_iff_left others).symm
  rw [only]
  have scale_eq : (∑ i ∈ T, L M / i) * D = localSum S (p^r) D * (L M / p^r) := by
    unfold localSum
    rw [sum_mul,sum_mul]
    refine sum_congr rfl ?_
    intro i hi
    obtain ⟨hs,hd⟩ := mem_filter.mp hi
    obtain ⟨h0,hM⟩ := mem_Icc.mp (sub hs)
    have ip : 0 < i := by omega
    have dd := cm _ (cofactor ip hM hd win (pow_pos hp.pos _))
    apply Nat.mul_left_cancel ip
    calc
      i * (L M / i * D) = L M * D := by
        rw [← mul_assoc, Nat.mul_div_cancel' (show i ∣ L M from cdvd (sub hs))]
      _ = (p^r * (L M / p^r)) * ((i/p^r) * (D/(i/p^r))) := by
        rw [Nat.mul_div_cancel' ll,Nat.mul_div_cancel' dd]
      _ = (p^r * (i/p^r)) * (D / (i/p^r) * (L M / p^r)) := by ac_rfl
      _ = _ := by rw [Nat.mul_div_cancel' hd]
  constructor
  · intro h
    have eq := dvd_mul_of_dvd_left h D
    rw [scale_eq] at eq
    exact (hp.dvd_mul.mp eq).resolve_right cop
  · intro h
    have eq := dvd_mul_of_dvd_left h (L M / p^r)
    rw [← scale_eq] at eq
    exact (hp.dvd_mul.mp eq).resolve_right unit

theorem local_le (hp : p.Prime) (sub : S ⊆ Icc 2 M) (win : M < p^r*(K+1)) :
    localSum S (p^r) D ≤ ∑ j ∈ Icc 1 K, D / j := by
  let T := S.filter (fun i => p^r ∣ i)
  have inside : T.image (fun i => i/p^r) ⊆ Icc 1 K := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    obtain ⟨hs,hd⟩ := mem_filter.mp hi
    obtain ⟨h0,hM⟩ := mem_Icc.mp (sub hs)
    exact cofactor (by omega) hM hd win (pow_pos hp.pos _)
  have inj : Set.InjOn (fun i => i/p^r) (T : Set ℕ) := by
    intro i hi j hj eq
    have a := congrArg (fun k => p^r * k) eq
    change p^r*(i/p^r) = p^r*(j/p^r) at a
    rwa [Nat.mul_div_cancel' (mem_filter.mp hi).2, Nat.mul_div_cancel' (mem_filter.mp hj).2] at a
  have hh := sum_le_sum_of_subset_of_nonneg (f := fun j => D/j) inside
    (fun _ _ _ => Nat.zero_le _)
  rwa [sum_image inj] at hh

theorem Candidate.ban (c : Candidate A M S) (hp : p.Prime) (hr : 0 < r)
    (win : M < p^r*(K+1)) (short : K < p) (cm : ∀ j ∈ Icc 1 K, j ∣ D)
    (dp : 0 < D) (unit : ¬p ∣ D) (small : (∑ j ∈ Icc 1 K, D / j) < p)
    (hd : p^r ∣ n) : n ∉ S := by
  intro hn
  obtain ⟨h0,hM⟩ := mem_Icc.mp (c.subset hn)
  have pl : p ≤ p^r := by simpa using Nat.pow_le_pow_right hp.pos hr
  have up := (Nat.le_of_dvd (by omega : 0 < n) hd).trans hM
  have ll : p^r ∣ L M := cdvd (mem_Icc.mpr ⟨hp.two_le.trans pl,up⟩)
  have dv := (power_row hp ll win short cm unit c.subset).mp (c.rows hp (pl.trans up))
  have pos : 0 < localSum S (p^r) D := by
    unfold localSum
    apply sum_pos _ ⟨n,mem_filter.mpr ⟨hn,hd⟩⟩
    intro i hi
    obtain ⟨hs,h⟩ := mem_filter.mp hi
    obtain ⟨l,u⟩ := mem_Icc.mp (c.subset hs)
    have row := cofactor (by omega) u h win (pow_pos hp.pos _)
    exact Nat.div_pos (Nat.le_of_dvd dp (cm _ row)) (mem_Icc.mp row).1
  exact small.not_ge ((Nat.le_of_dvd pos dv).trans (local_le hp c.subset win))

theorem Candidate.five (c : Candidate A M S) (hp : p.Prime) (big : 137 < p)
    (hr : 0 < r) (win : M < p^r*6) (hd : p^r ∣ n) : n ∉ S := by
  have cm : ∀ j ∈ Icc 1 5, j ∣ (60:ℕ) := by decide +kernel
  have u : ¬p ∣ 60 := fun h => (by have := Nat.le_of_dvd (by decide : 0 < 60) h; omega)
  have s : (∑ j ∈ Icc 1 5, (60:ℕ) / j) = 137 := by decide +kernel
  exact c.ban hp hr (K:=5) win (by omega) cm (by decide) u (s.trans_lt big) hd


#print axioms Candidate.subset
#print axioms Candidate.rows
#print axioms tail_small
#print axioms Candidate.cross
#print axioms power_unit
#print axioms skip_power
#print axioms cofactor
#print axioms power_row
#print axioms local_le
#print axioms Candidate.ban
#print axioms Candidate.five
end Strip29
