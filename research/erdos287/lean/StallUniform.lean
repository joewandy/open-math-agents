import StallNeighbours

/-! Uniform divisors fixed before choosing the prime p, the small
cofactor b or the candidate q. -/
namespace Gap287.G23.Stall
open Finset

def base (A K G D : ℕ) := seed A (neighbours K G) numerator (D+K)
def period (A K G D : ℕ) := modulus A (neighbours K G) numerator (base A K G D)

def fixed (A K G D a g : ℕ) (s : Bool) :=
  (numerator (a,g,s) (base A K G D)).primeFactors \ Icc 1 K

variable {A K G D a b g p : ℕ} {q : ℤ}

theorem base_spec (ha : 0 < A) (K G D : ℕ) :
    1 < base A K G D ∧ base A K G D ≡ 1 [MOD A] ∧
    ∀ i ∈ neighbours K G, D+K ≤ #(numerator i (base A K G D)).primeFactors :=
  (neighbours_family K G).seed_ok ha (D+K)

theorem reduced (ha : 0 < A) (K G D : ℕ) :
    0 < period A K G D ∧ (base A K G D).Coprime (period A K G D) := by
  obtain ⟨ht,one,_⟩ := base_spec ha K G D
  have f := neighbours_family K G
  exact ⟨f.mod_pos ha ht, f.mod_coprime ht one⟩

theorem fixed_spec (ha : 0 < A) (aa : 1 ≤ a ∧ a ≤ K) (gg : 1 ≤ g ∧ g ≤ G)
    (D : ℕ) (s : Bool) : D ≤ #(fixed A K G D a g s) ∧
    ∀ r ∈ fixed A K G D a g s, r.Prime ∧ K < r := by
  have hi := (mem_neighbours (s:=s)).mpr ⟨aa,gg⟩
  refine ⟨large_factors ((base_spec ha K G D).2.2 _ hi),?_⟩
  intro r hr
  obtain ⟨mem,large⟩ := mem_sdiff.mp hr
  have prime := (Nat.mem_primeFactors.mp mem).1
  exact ⟨prime,lt_of_not_ge fun small => large (mem_Icc.mpr ⟨prime.pos,small⟩)⟩

theorem class_one (ha : 0 < A) (hp : 1 < p) (congr : p ≡ base A K G D [MOD period A K G D]) :
    A ∣ p-1 := by
  have eq := (congr.of_dvd (mod_A A _ numerator _)).trans (base_spec ha K G D).2.1
  exact (Nat.modEq_iff_dvd' hp.le).mp eq.symm

theorem fixed_divisors (ha : 0 < A) (hp : 1 < p)
    (congr : p ≡ base A K G D [MOD period A K G D])
    (aa : 1 ≤ a ∧ a ≤ K) (gg : 1 ≤ g ∧ g ≤ G)
    (bb : 1 ≤ b ∧ b ≤ K) (s : Bool)
    (value : side s (a*p^g) = b*q.natAbs) :
    fixed A K G D a g s ⊆ q.natAbs.primeFactors := by
  have hi := (mem_neighbours (s:=s)).mpr ⟨aa,gg⟩
  have sub := (neighbours_family K G).retain (base_spec ha K G D).1 hp congr.symm hi
  exact (sdiff_subset_sdiff sub (Subset.refl (Icc 1 K))).trans
    (factors_of_quotient bb.1 bb.2 value)

def Many (K G D p : ℕ) : Prop :=
  ∀ a : ℕ, 1 ≤ a → a ≤ K → ∀ b : ℕ, 1 ≤ b → b ≤ K →
    ∀ g : ℕ, 1 ≤ g → g ≤ G → ∀ q : ℤ,
    |(a:ℤ)*(p:ℤ)^g - (b:ℤ)*q| = 1 →
    D ≤ #(q.natAbs.primeFactors \ Icc 1 K)

theorem class_many (ha : 0 < A) (hp : 1 < p)
    (congr : p ≡ base A K G D [MOD period A K G D]) : Many K G D p := by
  intro a ha₁ ha₂ b hb₁ hb₂ g hg₁ hg₂ q gap
  have gap' : |((a*p^g:ℕ):ℤ)-(b:ℤ)*q| = 1 := by push_cast; exact gap
  obtain ⟨s,value⟩ := sign_of_gap (power_large ha₁ hg₁ hp) gap'
  have sub := fixed_divisors ha hp congr ⟨ha₁,ha₂⟩ ⟨hg₁,hg₂⟩ ⟨hb₁,hb₂⟩ s value
  refine ((fixed_spec ha ⟨ha₁,ha₂⟩ ⟨hg₁,hg₂⟩ D s).1).trans (card_le_card ?_)
  exact fun _ hr => mem_sdiff.mpr ⟨sub hr,(mem_sdiff.mp hr).2⟩

#print axioms base_spec
#print axioms reduced
#print axioms fixed_spec
#print axioms class_one
#print axioms fixed_divisors
#print axioms class_many
end Gap287.G23.Stall
