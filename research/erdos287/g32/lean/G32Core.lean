import Exclusion
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.NormNum.Prime

namespace Gap287.G32
open Finset

set_option maxHeartbeats 1600000 in
/-- Every possible modular row containing 7, before any other constraints. -/
theorem mask131 :
    ∀ A ∈ (Icc 1 7 : Finset ℕ).powerset, 7 ∈ A →
      (∑ j ∈ A, 420 / j) % 131 = 0 → A = {1,4,6,7} := by
  decide +kernel


variable {M p r z : ℕ} {A : Finset ℕ}

/-- The row in the very same set being tested, including every zero entry.
    The filter/image argument follows G28's realRow, now specialized to 7. -/
theorem exactAnchor (hr : 0 < r)
    (sub : A ⊆ Icc 2 (7*131^r)) (last : 7*131^r ∈ A) (one : mass A = 1) :
    ∀ j : ℕ, j*131^r ∈ A ↔ j ∈ ({1,4,6,7} : Finset ℕ) := by
  let t : ℕ := 131^r
  have tp : 0 < t := pow_pos (by decide) _
  let F := A.filter (fun n => t ∣ n)
  let C := F.image (fun n => n/t)
  have cof (n : ℕ) (hn : n ∈ F) : n/t ∈ Icc 1 7 := by
    obtain ⟨hnA,dv⟩ := mem_filter.mp hn
    obtain ⟨pos,le⟩ := mem_Icc.mp (sub hnA)
    refine mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le tp).mpr (by
      rw [one_mul]; exact Nat.le_of_dvd (by omega) dv), ?_⟩
    exact Nat.le_of_mul_le_mul_right (by rw [Nat.div_mul_cancel dv]; exact le) tp
  have inj : Set.InjOn (fun n => n/t) ↑F := by
    intro i hi j hj eq
    change i/t = j/t at eq
    rw [← Nat.div_mul_cancel (show t ∣ i from (mem_filter.mp hi).2),
        ← Nat.div_mul_cancel (show t ∣ j from (mem_filter.mp hj).2), eq]
  have inside : C ⊆ Icc 1 7 := by
    intro j hj
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hj
    exact cof n hn
  have endpt : 7 ∈ C := mem_image.mpr ⟨7*t,mem_filter.mpr ⟨last,dvd_mul_left t 7⟩,
    Nat.mul_div_cancel _ tp⟩
  have clear : ∀ j ∈ (Icc 1 7 : Finset ℕ), j ∣ 420 := by decide
  have legal : 131 ∣ ∑ j ∈ C, 420/j := by
    unfold C
    rw [sum_image inj]
    apply row_dvd one (fun n hn => lt_of_lt_of_le (by decide : 0 < 2) (mem_Icc.mp (sub hn)).1)
      (by norm_num : Nat.Prime 131) hr
    exact fun n hn dv => clear _ (cof n (mem_filter.mpr ⟨hn,dv⟩))
  intro j
  rw [← mask131 C (mem_powerset.mpr inside) endpt (Nat.mod_eq_zero_of_dvd legal)]
  constructor
  · exact fun hj => mem_image.mpr ⟨j*t,mem_filter.mpr ⟨hj,dvd_mul_left t j⟩,
      Nat.mul_div_cancel _ tp⟩
  · intro hj
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hj
    obtain ⟨sel,dv⟩ := mem_filter.mp hn
    change n/t*t ∈ A
    rwa [Nat.div_mul_cancel dv]

/-- The square-root guard is carried explicitly for the analytic application.
    The shorter factorial test alone suffices to force absence. -/
def GoodPrime (M p : ℕ) : Prop :=
  p.Prime ∧ M < p*p ∧ (M/p).factorial * (M/p) < p

def Adjacent (M : ℕ) : Prop :=
  ∃ z p q : ℕ, 16*M < 100*z ∧ z+1 ≤ M ∧ p ≠ q ∧
    GoodPrime M p ∧ GoodPrime M q ∧ p ∣ z ∧ q ∣ z+1

theorem excluded (hp : GoodPrime M p) (sub : A ⊆ Icc 2 M) (one : mass A = 1)
    (hz : p ∣ z) : z ∉ A := by
  have bound (n : ℕ) (hn : n ∈ A) : n < p^1 * (M/p+1) := by
    rw [pow_one, Nat.mul_comm]
    apply lt_of_le_of_lt (mem_Icc.mp (sub hn)).2
    exact (Nat.div_lt_iff_lt_mul hp.1.pos).mp (Nat.lt_succ_self _)
  have pos (n : ℕ) (hn : n ∈ A) : 0 < n :=
    lt_of_lt_of_le (by decide : 0 < 2) (mem_Icc.mp (sub hn)).1
  exact fun hn => absent one pos hp.1 (by decide : 0 < 1) bound
    (by rw [Nat.mul_comm]; exact hp.2.2) z hn (by rw [pow_one]; exact hz)

/-- The omitted pair depends only on M, simultaneously for all exact sets.
    It lies strictly inside any such span starting at or below 0.16 M. -/
theorem commonOmission (h : Adjacent M) :
    ∃ z : ℕ, 16*M < 100*z ∧ z+1 ≤ M ∧
      ∀ A : Finset ℕ, A ⊆ Icc 2 M → mass A = 1 → z ∉ A ∧ z+1 ∉ A := by
  obtain ⟨x,p,q,lo,hi,_,hp,hq,a,b⟩ := h
  exact ⟨x,lo,hi,fun _ sub one => ⟨excluded hp sub one a, excluded hq sub one b⟩⟩

def Gap (A : Finset ℕ) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, a + 3 ≤ b ∧ ∀ n ∈ A, n ≤ a ∨ b ≤ n

theorem gap (h : Adjacent M) (sub : A ⊆ Icc 2 M) (last : M ∈ A) (one : mass A = 1)
    (early : ∃ m ∈ A, 100*m ≤ 16*M) : Gap A := by
  obtain ⟨x,lo,hi,miss⟩ := commonOmission h
  obtain ⟨nox,noy⟩ := miss A sub one
  obtain ⟨m,hm,low⟩ := early
  let left := A.filter (fun n => n < x)
  let right := A.filter (fun n => x ≤ n)
  have hl : left.Nonempty := ⟨m,mem_filter.mpr ⟨hm,by omega⟩⟩
  have hr : right.Nonempty := ⟨M,mem_filter.mpr ⟨last,by omega⟩⟩
  obtain ⟨ha,ax⟩ := mem_filter.mp (left.max'_mem hl)
  obtain ⟨hb,xb⟩ := mem_filter.mp (right.min'_mem hr)
  have bx : right.min' hr ≠ x := fun e => nox (e ▸ hb)
  have by' : right.min' hr ≠ x+1 := fun e => noy (e ▸ hb)
  refine ⟨_,ha,_,hb,by omega,?_⟩
  intro n hn
  rcases lt_or_ge n x with hh | hh
  · exact .inl (left.le_max' n (mem_filter.mpr ⟨hn,hh⟩))
  · exact .inr (right.min'_le n (mem_filter.mpr ⟨hn,hh⟩))

/-- Convert to a statement about successive indices, following G28Gap. -/
theorem orderedGap {k : ℕ} (hk : 2 ≤ k) (s : Fin k → ℕ)
    (mono : StrictMono s) (first : 1 < s ⟨0, by omega⟩)
    (one : (∑ i, 1 / (s i : ℝ)) = 1) (last : s ⟨k-1, by omega⟩ = M)
    (h : Adjacent M)
    (start : 100*s ⟨0, by omega⟩ ≤ 16*M ∨ ∃ r : ℕ, 0 < r ∧ M = 7*131^r) :
    ∃ i j : Fin k, j.val = i.val + 1 ∧ s i + 3 ≤ s j := by
  let F := univ.image s
  have mem (i : Fin k) : s i ∈ F := mem_image.mpr ⟨i,mem_univ _,rfl⟩
  have endpt : M ∈ F := last ▸ mem ⟨k-1,by omega⟩
  have sub : F ⊆ Icc 2 M := by
    intro n hn
    obtain ⟨i,_,rfl⟩ := mem_image.mp hn
    refine mem_Icc.mpr ⟨first.trans_le (mono.monotone (Fin.le_def.mpr (Nat.zero_le _))),?_⟩
    rw [← last]
    exact mono.monotone (Fin.le_def.mpr (show i.val ≤ k - 1 by omega))
  have unit : mass F = 1 := by
    unfold mass F
    rw [sum_image mono.injective.injOn]
    exact one
  have early : ∃ m ∈ F, 100*m ≤ 16*M := by
    rcases start with start | ⟨r,hr,rfl⟩
    · exact ⟨_,mem _,start⟩
    · have hit := (exactAnchor hr sub endpt unit 1).mpr (by decide)
      exact ⟨_,hit,by omega⟩
  obtain ⟨a,ha,b,hb,jump,split⟩ := gap h sub endpt unit early
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  obtain ⟨j,_,rfl⟩ := mem_image.mp hb
  have ij : i.val < j.val := Fin.lt_def.mp (mono.lt_iff_lt.mp (by omega))
  refine ⟨i,j,?_,jump⟩
  by_contra no
  let t : Fin k := ⟨i.val + 1, by omega⟩
  have it : i < t := Fin.lt_def.mpr (Nat.lt_succ_self _)
  have tj : t < j := Fin.lt_def.mpr (show i.val + 1 < j.val by omega)
  exact (split _ (mem t)).elim (mono it).not_ge (mono tj).not_ge

#print axioms mask131
#print axioms exactAnchor
#print axioms excluded
#print axioms commonOmission
#print axioms gap
#print axioms orderedGap
end Gap287.G32
