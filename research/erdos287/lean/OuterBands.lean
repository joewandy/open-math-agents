import OuterScale

/-!
A lower bound on the whole prime set suffices. The proof chooses three
arbitrary disjoint collections, without assumptions on subintervals.
-/

noncomputable section
namespace Gap287.G23.Outer

open Finset Real Rect Flex Five
open scoped Classical

def wide (L : ℝ) := OddSupport.band (90*L) (218*L)
def Bank (L : ℝ) (p : ℕ) (A : Finset ℕ) :=
  A ⊆ (wide L).erase p ∧ 3*L/ell L ≤ #A

variable {L u : ℝ} {p r : ℕ} (s : Five.Scale L u)

theorem split_rows (V : Finset ℕ) (n : ℕ) (many : 3*n ≤ #V) :
    ∃ A B R : Finset ℕ, A ⊆ V ∧ B ⊆ V ∧ R ⊆ V ∧
      Disjoint A B ∧ Disjoint (A ∪ B) R ∧ #A = n ∧ #B = n ∧ #R = n := by
  obtain ⟨A,hA⟩ := powersetCard_nonempty.mpr (show n ≤ #V by omega)
  obtain ⟨av,ca⟩ := mem_powersetCard.mp hA
  have rem := card_sdiff_add_card_eq_card av
  obtain ⟨B,hB⟩ := powersetCard_nonempty.mpr (show n ≤ #(V \ A) by omega)
  obtain ⟨bv,cb⟩ := mem_powersetCard.mp hB
  have ab : Disjoint A B := disjoint_sdiff.mono_right bv
  have both := union_subset av (bv.trans sdiff_subset)
  have rem' := card_sdiff_add_card_eq_card both
  rw [card_union_of_disjoint ab] at rem'
  obtain ⟨R,hR⟩ := powersetCard_nonempty.mpr (show n ≤ #(V \ (A ∪ B)) by omega)
  obtain ⟨rv,cr⟩ := mem_powersetCard.mp hR
  exact ⟨A,B,R,av,bv.trans sdiff_subset,rv.trans sdiff_subset,ab,
    disjoint_sdiff.mono_right rv,ca,cb,cr⟩

include s

theorem banks {Y : Finset ℕ} (en : 10*L/ell L ≤ #Y) (p : ℕ) :
    ∃ A B R : Finset ℕ, A ⊆ Y.erase p ∧ B ⊆ Y.erase p ∧ R ⊆ Y.erase p ∧
      Disjoint A B ∧ Disjoint (A ∪ B) R ∧ 3*L/ell L ≤ #A ∧ 3*L/ell L ≤ #B ∧ 3*L/ell L ≤ #R := by
  let n := ⌈3*L/ell L⌉₊
  have ep := s.ep
  have lp := s.lp
  have space : 4 ≤ L/ell L := by
    rw [le_div_iff₀ ep]
    linarith only [s.leads,mul_le_mul_of_nonneg_right s.large ep.le,ep]
  have er : (#Y:ℝ) ≤ #(Y.erase p)+1 := by
    have sub : Y ⊆ insert p (Y.erase p) := by
      intro j hj
      by_cases eq : j = p
      · exact mem_insert.mpr (.inl eq)
      exact mem_insert.mpr (.inr (mem_erase.mpr ⟨eq,hj⟩))
    exact_mod_cast (card_le_card sub).trans (card_insert_le _ _)
  have many : 3*n ≤ #(Y.erase p) := by
    have round : (n:ℝ) < 3*L/ell L + 1 := Nat.ceil_lt_add_one (by positivity)
    rw [mul_div_assoc] at round en
    exact_mod_cast (show 3*(n:ℝ) ≤ #(Y.erase p) by linarith only [space,round,en,er])
  obtain ⟨A,B,R,av,bv,rv,ab,ar,ca,cb,cr⟩ := split_rows _ n many
  refine ⟨A,B,R,av,bv,rv,ab,ar,?_⟩
  rw [ca,cb,cr]
  exact ⟨Nat.le_ceil _,Nat.le_ceil _,Nat.le_ceil _⟩

theorem row_bounds (hr : r ∈ wide L) :
    r.Prime ∧ 90*L < r ∧ (r:ℝ) ≤ 218*L := by
  have := s.lp
  exact (OddSupport.mem_band (by positivity) (by positivity)).mp hr

theorem row_info (hr : r ∈ (wide L).erase p) :
    r.Prime ∧ 90*L < r ∧ (r:ℝ) ≤ 218*L ∧ r ≠ p ∧ K L u < r := by
  obtain ⟨diff,inside⟩ := mem_erase.mp hr
  obtain ⟨pr,lo,hi⟩ := row_bounds s inside
  exact ⟨pr,lo,hi,diff,K_small s (by linarith only [room s,lo,s.lp])⟩

theorem row_test (hr : r ∈ wide L) :
    r.Prime ∧ X L u < r ∧ 2*a L/3 ≤ log r ∧ r ≤ N L := by
  obtain ⟨pr,lo,hi⟩ := row_bounds s hr
  have lr : L < r := by linarith only [s.lp,lo]
  have xp : (X L u:ℝ) < r := ((limit_times s).trans (room s)).trans_lt lr
  have lg : ell L ≤ log r := log_le_log s.lp lr.le
  have ub : (r:ℝ) ≤ N L := hi.trans (le_trans (by linarith only [s.lp] : 218*L ≤ 220*L) (Nat.le_ceil _))
  exact ⟨pr,by exact_mod_cast xp,by linarith only [lg,s.a_high,s.large],by exact_mod_cast ub⟩

theorem exceptions {E : Finset ℕ} (cap : (#E:ℝ) ≤ N L/(a L)^90) :
    (#E:ℝ) ≤ 0.5*L/ell L := by
  have ep := s.ep
  have ap := s.ap
  have space : 442*ell L ≤ (a L)^90 := by
    have lo : 442 ≤ a L := by linarith only [s.large,s.a_low]
    refine le_trans ?_ (pow_le_pow_right₀ (show 1 ≤ a L by linarith) (show 2 ≤ (90:ℕ) by decide))
    rw [sq]
    exact mul_le_mul lo s.a_low ep.le ap.le
  have ub : (N L:ℝ) ≤ 221*L := by
    have := s.lp
    linarith only [s.one,show (N L:ℝ) < 220*L+1 from Nat.ceil_lt_add_one (by positivity)]
  refine cap.trans ((div_le_div_iff₀ (by positivity) ep).mpr ?_)
  linarith only [mul_le_mul_of_nonneg_right ub ep.le,mul_le_mul_of_nonneg_left space s.lp.le]

#print axioms split_rows
#print axioms banks
#print axioms row_bounds
#print axioms row_info
#print axioms row_test
#print axioms exceptions
end Gap287.G23.Outer
end
