import G41DoubleSlots
import G41DoubleReal

noncomputable section G41DetectRoster

/-! Separate the shared coordinates and the two nested choices. An
auxiliary assignment stays intact. Only its first modulus and the root
at that modulus enter the shared label. The joint squarefree test is
inside the sum and is preserved under each allowed replacement. -/
namespace Gap287.G41.Roster
open Finset Double
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

structure Part (U : Type) where
  set : Finset U
  size : U → ℕ
  wt : U → ℂ

structure Data (U V W L H : Type) where
  s : Part U
  a : Part V
  b : Part W
  c : Part L
  aux : Finset H
  q : H → ℕ
  d : H → ℕ
  base : H → ℕ
  coeff : H → ℂ
  α : ℤ
  value : U → V → W → L → H → ℕ

abbrev Row (U : Type) := U × ℕ × ℕ
abbrev Col (V W L H : Type) := V × W × L × H

namespace Data
variable {U V W L H : Type} (z : Data U V W L H)

def sig (h : H) := (z.q h, z.base h % z.q h)
def common (i : Row U) := z.s.size i.1 * i.2.1
def rest (j : Col V W L H) :=
  z.a.size j.1 * (z.b.size j.2.1 * (z.c.size j.2.2.1 * z.d j.2.2.2))
def main (u : U) (j : Col V W L H) :=
  z.s.size u * (z.a.size j.1 * (z.b.size j.2.1 * z.c.size j.2.2.1))
def auxMod (h : H) := z.q h * z.d h
def root (u : U) (j : Col V W L H) := z.value u j.1 j.2.1 j.2.2.1 j.2.2.2
def innerWeight (j : Col V W L H) :=
  z.a.wt j.1 * (z.b.wt j.2.1 * (z.c.wt j.2.2.1 * z.coeff j.2.2.2))
def outerWeight (i : Row U) := z.s.wt i.1
def entries := z.a.set ×ˢ z.b.set ×ˢ z.c.set ×ˢ z.aux
def inside (i : Row U) := z.entries.filter fun j =>
  z.sig j.2.2.2 = i.2 ∧ Squarefree (z.common i * z.rest j)
def rows := z.s.set ×ˢ z.aux.image z.sig
def outside := z.rows.filter fun i => (z.inside i).Nonempty
def seen := z.outside.biUnion z.inside

structure Sound : Prop where
  unit : ∀ i ∈ z.outside, ∀ j ∈ z.inside i, (z.root i.1 j).Coprime (z.common i*z.rest j)
  main : ∀ i ∈ z.outside, ∀ j ∈ z.inside i,
    (z.root i.1 j:ℤ) ≡ z.α [ZMOD z.main i.1 j]
  aux : ∀ i ∈ z.outside, ∀ j ∈ z.inside i,
    z.root i.1 j ≡ z.base j.2.2.2 [MOD z.auxMod j.2.2.2]

variable {z} {i : Row U} {j k : Col V W L H}
theorem row (hi : i ∈ z.outside) : i.1 ∈ z.s.set :=
  (mem_product.mp (mem_filter.mp hi).1).1

theorem full (hi : i ∈ z.outside) : (z.inside i).Nonempty :=
  (mem_filter.mp hi).2

theorem atRow (hj : j ∈ z.inside i) : z.sig j.2.2.2 = i.2 :=
  (mem_filter.mp hj).2.1

theorem sq (hj : j ∈ z.inside i) : Squarefree (z.common i * z.rest j) :=
  (mem_filter.mp hj).2.2

theorem slots (hj : j ∈ z.inside i) :
    j.1 ∈ z.a.set ∧ j.2.1 ∈ z.b.set ∧ j.2.2.1 ∈ z.c.set ∧ j.2.2.2 ∈ z.aux := by
  simpa only [entries,mem_product] using (mem_filter.mp hj).1

theorem product (hj : j ∈ z.inside i) :
    z.common i * z.rest j = z.main i.1 j * z.auxMod j.2.2.2 := by
  unfold common rest main auxMod
  rw [← atRow hj]
  dsimp [sig]
  ring

theorem qeq (hj : j ∈ z.inside i) : z.q j.2.2.2 = i.2.1 :=
  congrArg Prod.fst (atRow hj)

theorem modEq (hj : j ∈ z.inside i) (hk : k ∈ z.inside i) :
    z.base j.2.2.2 ≡ z.base k.2.2.2 [MOD i.2.1] := by
  have a : z.base j.2.2.2 % z.q j.2.2.2 = i.2.2 := congrArg Prod.snd (atRow hj)
  have b : z.base k.2.2.2 % z.q k.2.2.2 = i.2.2 := congrArg Prod.snd (atRow hk)
  rw [qeq hj] at a
  rw [qeq hk] at b
  exact a.trans b.symm

variable (z)
def atom (e : z.Sound) (i : Row U) (j : Col V W L H) : Atom :=
  if h : i ∈ z.outside ∧ j ∈ z.inside i then
    ⟨z.common i,z.rest j,z.root i.1 j,
      Nat.pos_of_ne_zero (Nat.squarefree_mul_iff.mp (sq h.2)).2.1.ne_zero,
      Nat.pos_of_ne_zero (Nat.squarefree_mul_iff.mp (sq h.2)).2.2.ne_zero,
      e.unit _ h.1 _ h.2⟩
  else ⟨1,1,1,by decide,by decide,by decide⟩

def family (e : z.Sound) : Double.Family (Row U) (Col V W L H) :=
  ⟨z.outside,z.inside,z.atom e,fun _ j => z.innerWeight j⟩

variable {z} (e : z.Sound)

theorem parts (hi : i ∈ z.outside) (hj : j ∈ z.inside i) :
    ((z.family e).atom i j).s = z.common i ∧
    ((z.family e).atom i j).r = z.rest j ∧
    ((z.family e).atom i j).c = z.root i.1 j := by
  simp only [family,atom,dite_eq_left (And.intro hi hj),and_self]

theorem value_eq (hi : i ∈ z.outside) (hj : j ∈ z.inside i) :
    ((z.family e).atom i j).q = z.common i * z.rest j := by
  rw [Atom.q,(parts e hi hj).1,(parts e hi hj).2.1]

include e in
theorem partner (hi : i ∈ z.outside) (hj : j ∈ z.inside i) (hk : k ∈ z.inside i)
    {m : ℕ} (a : m ∣ z.main i.1 j) (b : m ∣ z.main i.1 k) :
    z.root i.1 j ≡ z.root i.1 k [MOD m] :=
  Int.natCast_modEq_iff.mp (((e.main _ hi _ hj).of_dvd (Int.natCast_dvd_natCast.mpr a)).trans
    ((e.main _ hi _ hk).of_dvd (Int.natCast_dvd_natCast.mpr b)).symm)

theorem agree (hi : i ∈ z.outside) (hj : j ∈ z.inside i) (hk : k ∈ z.inside i) :
    ((z.family e).atom i j).c ≡ ((z.family e).atom i k).c [MOD z.common i] := by
  have sf := (Nat.squarefree_mul_iff.mp (sq hj)).2.1
  rw [(parts e hi hj).2.2,(parts e hi hk).2.2]
  refine (Nat.modEq_and_modEq_iff_modEq_mul (Nat.coprime_of_squarefree_mul sf)).mp
    ⟨partner e hi hj hk (dvd_mul_right _ _) (dvd_mul_right _ _),?_⟩
  have t (l) (hl : l ∈ z.inside i) : z.root i.1 l ≡ z.base l.2.2.2 [MOD i.2.1] :=
    (e.aux _ hi _ hl).of_dvd (by rw [← qeq hl]; exact dvd_mul_right _ _)
  exact (t _ hj).trans ((modEq hj hk).trans (t _ hk).symm)

theorem target (hi : i ∈ z.outside) (hj : j ∈ z.inside i) (hk : k ∈ z.inside i)
    (same : j.2.2.2 = k.2.2.2) {b : ℕ}
    (bj : z.s.size i.1 * b ∣ z.main i.1 j) (bk : z.s.size i.1 * b ∣ z.main i.1 k) :
    ((z.family e).atom i k).c ≡ ((z.family e).atom i j).c
      [MOD ((z.family e).atom i j).s*(b*z.d j.2.2.2)] := by
  have sf := sq hj
  rw [product hj] at sf
  have cp := (Nat.coprime_of_squarefree_mul sf).of_dvd_left bj
  have h : ((z.family e).atom i j).s*(b*z.d j.2.2.2) =
      z.s.size i.1 * b * z.auxMod j.2.2.2 := by
    rw [(parts e hi hj).1,common,auxMod,qeq hj]
    ring
  rw [h,(parts e hi hk).2.2,(parts e hi hj).2.2]
  refine (Nat.modEq_and_modEq_iff_modEq_mul cp).mp ⟨partner e hi hk hj bk bj,?_⟩
  have a := e.aux _ hi _ hj
  rw [same] at a ⊢
  exact (e.aux _ hi _ hk).trans a.symm
end Data

end Gap287.G41.Roster
end G41DetectRoster
