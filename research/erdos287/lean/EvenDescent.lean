import EvenState

/-! Choose the residue correction for each successive three-digit block.
All choices are made on a single progressively reduced set. -/

noncomputable section
namespace Gap287.G23.EvenPower
open Finset Five LevelClear Real
open scoped Classical

variable {N M p j c : ℕ} {u : ℝ} {Z : ℕ → Prop} {S : Finset ℕ}

theorem Block.perform (h : Block N p j) (s : Scale (log N) u) (unit : ¬ p ∣ c)
    (stack : Stack N (p^(j+3)*c)) (top : p^(j+3)*c ∣ D N)
    (r : Ready N u Z (p^(j+3)*c) S) :
    ∃ T ⊆ S, Ready N u Z (nextGrid N p j c) T := by
  obtain ⟨z,hz⟩ := r.integral
  obtain ⟨V,valid,target⟩ := h.supply s ((c:ZMod (p^3))⁻¹*(z:ZMod (p^3)))
  have div : ∀ k ∈ V, k ∣ c := by
    intro k hk
    exact (h.prime.coprime_pow_of_not_dvd (valid k hk).unit).dvd_of_dvd_mul_left
      ((valid k hk).small.trans stack.base)
  have removed : ∀ n ∈ sites (p^(j+3)) V, Removed N u (p^(j+3)*c) (nextGrid N p j c) n := by
    intro n hn
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hn
    have ok := valid k hk
    exact ⟨ok.interior,ok.even,Nat.mul_dvd_mul_left _ (div k hk),
      fun bad => h.lower unit ((Nat.dvd_mul_right _ k).trans bad),ok.left,ok.right⟩
  have sub : sites (p^(j+3)) V ⊆ S := by
    intro n hn
    have site := removed n hn
    exact r.full _ (mem_Icc.mpr ⟨site.inside.1.le,site.inside.2.le⟩) site.prior
  have step := h.grid_step unit hz sub (fun k hk => (valid _ hk).positive)
    (fun k hk => (valid _ hk).unit) div target
  exact ⟨_,sdiff_subset,r.remove top (h.smaller unit stack).1
    (h.next unit stack).base step removed⟩

theorem Ready.descend (s : Scale (log N) u) (stack : Stack N M) (top : M ∣ D N)
    (r : Ready N u Z M S) : ∃ T ⊆ S, Ready N u Z (Q N) T := by
  induction M using Nat.strong_induction_on generalizing S with
  | h M ih =>
    by_cases done : M = Q N
    · exact ⟨S,Subset.rfl,done ▸ r⟩
    obtain ⟨p,j,c,h,rfl,unit⟩ := stack.pick done
    obtain ⟨dv,lt⟩ := h.smaller unit stack
    obtain ⟨U,sub,step⟩ := h.perform s unit stack top r
    obtain ⟨T,le,final⟩ := ih _ lt (h.next unit stack) (dv.trans top) step
    exact ⟨T,le.trans sub,final⟩

/-- The complete transfer retains the two endpoint bits. -/
theorem transfer (s : Scale (log N) u) (omitted : ∀ n, Z n → short N (D N) u n)
    (ext : Extension N (D N) u Z S) : ∃ T ⊆ S, Ready N u Z (Q N) T :=
  Ready.descend s (top N) dvd_rfl (initial omitted ext)

end Gap287.G23.EvenPower
end
