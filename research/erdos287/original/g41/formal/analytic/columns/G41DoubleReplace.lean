import G41DoublePlate

/-! Swapping one chosen product while keeping fixed the part removed
at the intersection. All estimates here precede character orthogonality
and make no use of a genericity assumption on either target. -/
noncomputable section
namespace Gap287.G41.Double
open Finset MeasureTheory Erdos287 Erdos287.PairPrimeMoment Erdos287.RatioAverage
open scoped Classical SchwartzMap FourierTransform
attribute [local instance] lcmNeZero
set_option maxHeartbeats 1800000

open Gap287.G41.Projection
universe u v o₀ a₀ b₀ k₀
variable {I : Type u} {J : Type v} {O : Type o₀} {A₁ : Type a₀} {A₂ : Type b₀}
    {Label : Type k₀} {f : Family I J} {D N : ℕ} {W M : ℝ} {α : ℤ}
    {z : Allocation f D α} {β : ℕ → ℂ} {C : Finset ℕ}


universe r₁ r₂ u₁
variable {B₁ : Type r₁} {B₂ : Type r₂} {Bucket : Type u₁}
  {s : I → ℕ} {A : Type a₀} {B : Type b₀}

namespace Recipe
variable (r : Recipe f α s A B)
variable {i i' : I} {j k : J} {d n : ℕ} {x : A}

theorem across (hi : i ∈ f.outside) (hj : j ∈ f.inside i)
    (hk : k ∈ f.inside i') (sq : Squarefree (f.atom i j).q)
    (hd : d ∣ (f.atom i j).r)
    (e : i = i') (a : r.fixed i j = r.fixed i' k) (b : r.part i j d = r.part i' k d) :
    (f.atom i j).c ≡ (f.atom i' k).c [MOD (f.atom i j).s * (d * r.core i (r.fixed i j) d)] := by
  subst i'
  exact (r.consistent hi hj hk sq hd a (b.symm ▸ Nat.gcd_dvd_right d (r.value i k))).symm

theorem swap (hi : i ∈ f.outside) (hj : j ∈ f.inside i)
    (sq : Squarefree (f.atom i j).q) (hd : d ∣ (f.atom i j).r)
    (hx : x ∈ r.selected) (xx : r.a x = r.part i j d * n)
    (fresh : n.Coprime ((f.atom i j).s * (d * r.core i (r.fixed i j) d))) :
    ∃ k ∈ f.inside i, r.chosen i k = x ∧ r.fixed i k = r.fixed i j ∧
      r.part i k d = r.part i j d ∧ (f.atom i k).r = d * (r.core i (r.fixed i j) d * n) ∧
      (f.atom i k).c ≡ (f.atom i j).c [MOD (f.atom i j).s * d] := by
  have h := r.recover hi hj sq hd
  have nc := (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_right.mp fresh).2).1
  have u : (r.a x).Coprime ((f.atom i j).s * r.key i (r.fixed i j)) := by
    rw [xx,Nat.coprime_mul_iff_left]
    refine ⟨(r.separated hi hj sq).of_dvd_left (Nat.gcd_dvd_right _ _),?_⟩
    rw [← h] at fresh
    exact fresh.of_dvd_right (Nat.mul_dvd_mul_left _ (dvd_mul_left _ _))
  obtain ⟨k,hk,a,b⟩ := r.replace _ hi _ hj x hx u
  have val : r.value i k = r.part i j d * n := by rw [value,a,xx]
  have cut : r.part i k d = r.part i j d := by
    rw [part,val,Slice.newGcd (show r.part i j d ∣ d from Nat.gcd_dvd_left _ _) nc]
  refine ⟨k,hk,a,b,cut,?_,?_⟩
  · rw [r.whole hi hk,val,b,← mul_assoc d,← h]
    ring
  have t := r.consistent hi hj hk sq hd b.symm (by rw [val]; exact dvd_mul_right _ _)
  exact t.of_dvd (Nat.mul_dvd_mul_left _ (dvd_mul_right _ _))

#print axioms swap
end Recipe

namespace Plans
variable (p : Plans f α A₁ B₁ A₂ B₂)
variable {u t : Seed f D N}

theorem fixed
    (i : u.i.1 = t.i.1) (x : p.fix₁ u = p.fix₁ t) (y : p.fix₂ u = p.fix₂ t)
    (g : u.g = t.g) (l : u.l = t.l) (r : u.r = t.r) (d : u.overlap = t.overlap)
    (s₁ : p.del₁ u = p.del₁ t) (s₂ : p.del₂ u = p.del₂ t) :
    p.plate u = p.plate t := by
  obtain ⟨hu,hj,hk⟩ := f.mem.mp u.mem
  obtain ⟨_,hm,hn⟩ := f.mem.mp t.mem
  have e₁ : p.left.part u.i.1 u.i.2.1 u.overlap =
      p.left.part t.i.1 t.i.2.1 u.overlap := by
    unfold del₁ at s₁
    rw [← d] at s₁
    exact s₁
  have e₂ : p.right.part u.i.1 u.i.2.2 u.overlap =
      p.right.part t.i.1 t.i.2.2 u.overlap := by
    unfold del₂ at s₂
    rw [← d] at s₂
    exact s₂
  have a := p.left.across hu hj hm (p.squarefree _ hu _ hj)
    (show u.overlap ∣ (f.fst u.i).r from Nat.gcd_dvd_left _ _) i x e₁
  have b := p.right.across hu hk hn (p.squarefree _ hu _ hk)
    (show u.overlap ∣ (f.snd u.i).r from Nat.gcd_dvd_right _ _) i y e₂
  apply p.plateEq i x y g l r d s₁ s₂
  · apply a.of_dvd
    change (u.strip (p.allocation D)).firstMod ∣
      (f.fst u.i).s * (u.overlap * u.left (p.allocation D))
    rw [(u.strip (p.allocation D)).shared,Seed.left,Seed.overlap,Stripped.firstMod]
    exact ⟨(u.strip (p.allocation D)).s*(u.strip (p.allocation D)).b₁,by ring⟩
  apply b.of_dvd
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) _

#print axioms fixed
end Plans
end Gap287.G41.Double
