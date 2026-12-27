import LevelState
import LevelStep

/-! Apply the modular correction at one exposed top power and
continue by strong induction on the current multiplier. -/

noncomputable section
namespace Gap287.G23.LevelClear
open Finset Five Real
open scoped Classical

variable {N D M p e c : ℕ} {u : ℝ} {Z : ℕ → Prop} {S : Finset ℕ}

theorem reduced_dvd (p e c : ℕ) : p^e*c ∣ p^(e+1)*c := by
  rw [pow_succ',Nat.mul_assoc]
  exact Nat.dvd_mul_left _ _

theorem State.descend (b : Basis N D u) (data : Prescription N D u Z)
    (h : Actual N p e u) (unit : ¬ p ∣ c) (base : D ∣ p^e*c)
    (s : State N D u Z (p^(e+1)*c) S) (coverage : h.level.Covers (active N D) Z) :
    ∃ S' ⊆ S, State N D u Z (p^e*c) S' := by
  obtain ⟨z,hz⟩ := s.integral
  obtain ⟨T,clear,residue⟩ := coverage ((c:ZMod p)⁻¹*(z:ZMod p))
  have div : ∀ k ∈ T, k ∣ c := fun k hk =>
    b.cofactor h (clear k hk).1 (clear k hk).2.2.1 (clear k hk).2.2.2.2.1
      (base.trans (reduced_dvd ..))
  have sub : sites (p^(e+1)) T ⊆ S := by
    intro n hn
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hn
    obtain ⟨_,_,_,left,right,off,_,_⟩ := clear k hk
    exact s.available data (mem_Icc.mpr ⟨left.le,right.le⟩) off
      (Nat.mul_dvd_mul_left _ (div k hk))
  have step := descend_grid h.prime unit hz sub (fun k hk => (clear k hk).1)
    (fun k hk => (clear k hk).2.2.1) div residue
  refine ⟨S \ sites (p^(e+1)) T,sdiff_subset,sdiff_subset.trans s.inside,step,
    fun n zn hn => s.omitted n zn (mem_sdiff.mp hn).1,?_⟩
  intro n hn miss
  by_cases del : n ∈ sites (p^(e+1)) T
  · obtain ⟨k,hk,rfl⟩ := mem_image.mp del
    obtain ⟨_,even,_,left,right,off,before,after⟩ := clear k hk
    exact Or.inr ⟨⟨left,right⟩,dvd_mul_of_dvd_right even _,off,before,after,
      fun dvd => removed_power h.prime unit ((Nat.dvd_mul_right _ k).trans dvd)⟩
  · exact (s.other n hn fun hs => miss (mem_sdiff.mpr ⟨hs,del⟩)).imp_right
      fun x => x.persists (reduced_dvd ..)

def AllLevels (N D : ℕ) (u : ℝ) (Z : ℕ → Prop) :=
  ∀ p e : ℕ, ∀ h : Actual N p e u, active N D p (e+1) → h.level.Covers (active N D) Z

theorem State.complete (b : Basis N D u) (data : Prescription N D u Z)
    (all : AllLevels N D u Z) (base : D ∣ M) (top : M ∣ enlarged N D u)
    (s : State N D u Z M S) : ∃ Y ⊆ S, Extension N D u Z Y := by
  induction M using Nat.strong_induction_on generalizing S with
  | h M ih =>
    by_cases done : M = D
    · exact ⟨S,Subset.rfl,s.finish data done⟩
    obtain ⟨p,e,c,rfl,h,act,unit,next,lt⟩ := b.step base top done
    obtain ⟨T,sub,state⟩ := State.descend b data h unit next s (all p e h act)
    obtain ⟨Y,smaller,endstate⟩ := ih _ lt next ((reduced_dvd ..).trans top) state
    exact ⟨Y,smaller.trans sub,endstate⟩

theorem extend (b : Basis N D u) (data : Prescription N D u Z)
    (all : AllLevels N D u Z) : ∃ Y, Extension N D u Z Y := by
  obtain ⟨Y,_,ok⟩ := State.complete b data all (base_dvd ..) dvd_rfl (start b data)
  exact ⟨Y,ok⟩

end Gap287.G23.LevelClear
end
