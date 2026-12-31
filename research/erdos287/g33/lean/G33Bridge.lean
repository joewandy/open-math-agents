import G32Core
import G33Moments
import G33Centres

namespace Gap287.G33
open Finset

/-- The scale S, common numerator D*n+u and label data h and b for
one family. Every hit used here belongs to the moments' sample itself. -/
structure Layout (N S D u : ℕ) (a : ℝ) (c : Fin 6 → ℝ)
    (X : Finset ℕ) (H : Hits) (h b : ℕ → ℕ) : Prop where
  pos : 0 < S
  interval : ∀ n ∈ X, a*S*N < ((D*n : ℕ) : ℝ) ∧ ((D*n : ℕ) : ℝ) ≤ (a+0.01)*S*N
  shift : ∀ n ∈ X, ∀ i : Fin 6, ∀ x ∈ H n i,
    c i * S ≤ (h x : ℝ) ∧ (h x : ℝ) < (c i + 0.0001)*S ∧
    ((u+h x : ℕ) : ℝ) < 0.0001*S*N
  hit : ∀ n ∈ X, ∀ i : Fin 6, ∀ x ∈ H n i,
    ∃ p, G32.GoodPrime N p ∧ D*n + (u+h x) = b x * p
  divides : ∀ n ∈ X, ∀ i j : Fin 6, i < j → ∀ x ∈ H n i, ∀ y ∈ H n j,
    (h y - h x) ∣ b x ∧ (h y - h x) ∣ b y

/-- This is the input proved on paper. A new sample can be chosen for each
requested placement. The hits on that sample are common to both hypotheses. -/
def SieveInput (N : ℕ) : Prop :=
  ∀ (a : ℝ), (a = 0.965 ∨ a = 0.98) → ∀ c : Fin 6 → ℝ,
    (∀ i, 0 ≤ c i ∧ c i ≤ 10005) →
    (∀ i j, i < j → 1 ≤ c j - c i) →
    ∃ X P Q H T S D u h b, Moments X P Q H T ∧ Layout N S D u a c X H h b

variable {N S D u n x y : ℕ} {a : ℝ} {c : Fin 6 → ℝ}
  {X : Finset ℕ} {H : Hits} {h b : ℕ → ℕ} {i j : Fin 6}

theorem crossing (g : Layout N S D u a c X H h b)
    (hn : n ∈ X) (hij : i < j) (sep : 1 ≤ c j - c i)
    (hx : x ∈ H n i) (hy : y ∈ H n j) :
    ∃ z : ℕ, Omitted N z ∧ a * N < (c j - c i + 0.0001) * z ∧
      (c j - c i - 0.0001) * ((z : ℝ)+1) < (a+0.0101) * N := by
  let d := h y - h x
  obtain ⟨lx,ux,_⟩ := g.shift n hn i x hx
  obtain ⟨ly,uy,small⟩ := g.shift n hn j y hy
  have hs : 0 < (S : ℝ) := by exact_mod_cast g.pos
  have inc : h x < h y := by
    have sep' := mul_le_mul_of_nonneg_right sep hs.le
    exact_mod_cast (show (h x : ℝ) < h y by linarith)
  have pos : 0 < d := Nat.sub_pos_of_lt inc
  have cast : (d : ℝ) = h y - (h x : ℝ) := Nat.cast_sub inc.le
  have dl : (c j - c i - 0.0001)*S ≤ (d : ℝ) := by linarith
  have dh : (d : ℝ) ≤ (c j - c i + 0.0001)*S := by linarith
  obtain ⟨p,hp,ep⟩ := g.hit n hn i x hx
  obtain ⟨q,hq,eq⟩ := g.hit n hn j y hy
  obtain ⟨⟨v,hv⟩,⟨t,ht⟩⟩ := g.divides n hn i j hij x hx y hy
  let z := v*p
  have first : d*z = D*n + (u+h x) := by rw [ep,hv,Nat.mul_assoc]
  have last : d*(z+1) = D*n + (u+h y) := by
    rw [Nat.mul_add,first,Nat.mul_one]
    unfold d
    omega
  have next : z+1 = t*q := by
    apply Nat.eq_of_mul_eq_mul_left pos
    rw [last,eq,ht,Nat.mul_assoc]
  have pd : p ∣ z := dvd_mul_left p v
  have qd : q ∣ z+1 := next.symm ▸ dvd_mul_left q t
  obtain ⟨low,high⟩ := g.interval n hn
  refine ⟨z,fun A sub one =>
    ⟨G32.excluded hp sub one pd,G32.excluded hq sub one qd⟩,?_,?_⟩
  · have f : (d : ℝ)*z = ((D*n : ℕ) : ℝ) + ((u+h x : ℕ) : ℝ) := by
      exact_mod_cast first
    by_contra! bad
    linarith only [low,f,mul_le_mul_of_nonneg_left bad hs.le,
      mul_le_mul_of_nonneg_right dh (Nat.cast_nonneg (α := ℝ) z),
      Nat.cast_nonneg (α := ℝ) (u+h x)]
  · have e : (d : ℝ)*((z : ℝ)+1) = ((D*n : ℕ) : ℝ) + ((u+h y : ℕ) : ℝ) := by
      exact_mod_cast last
    by_contra! bad
    linarith only [high,small,e,mul_le_mul_of_nonneg_left bad hs.le,
      mul_le_mul_of_nonneg_right dl (show 0 ≤ (z : ℝ) + 1 by positivity)]

theorem placed (input : SieveInput N) : Placements N := by
  intro slope slopeOK p box spaced
  obtain ⟨_,_,_,_,_,_,_,_,_,_,m,g⟩ := input slope slopeOK p box spaced
  obtain ⟨r,hr,i,j,lt,⟨_,hx⟩,⟨_,hy⟩⟩ := twoGroups m
  obtain ⟨z,rest⟩ := crossing g hr lt (spaced i j lt) hx hy
  exact ⟨i,j,z,lt,rest⟩

theorem separated {L R : ℕ} (hl : 0<L) (hr : R ≤ 1000*L)
    (sieve : ∀ U : ℕ, L ≤ U → U ≤ R → SieveInput U) : Separated L R :=
  separatedFromPlacement hl hr (fun U l r => placed (sieve U l r))

theorem countFromSieve {L R : ℕ} (hl : 0<L) (hr : R ≤ 1000*L)
    (sieve : ∀ U : ℕ, L ≤ U → U ≤ R → SieveInput U) :
    53*R + 1 ≤ 100*(safeCount L (R+1) + L) :=
  coverageClosed (separated hl hr sieve)

#print axioms crossing
#print axioms placed
#print axioms separated
#print axioms countFromSieve
end Gap287.G33
