import G41ClassicalActual

/-! Recovering a genuine auxiliary assignment after separating the
shared modulus q and complementary modulus d. -/
noncomputable section
namespace Gap287.G41.Double
open Finset Setup Smooth
open scoped Classical
set_option maxHeartbeats 2000000

namespace LabelCount
variable {a : Main.Data} {v i j p t q d b b₁ b₂ : ℕ} {E E₁ E₂ : Roots.Assignment}

/-- Zero denotes absence, so label zero is represented by one. -/
def index (E : Roots.Assignment) (p : ℕ) :=
  if h : ∃ t, (p,t) ∈ E then h.choose+1 else 0

theorem indexAt (ok : Roots.Valid a v i j E) (x : (p,t) ∈ E) : index E p = t+1 := by
  have h : ∃ t, (p,t) ∈ E := ⟨t,x⟩
  have e : (p,h.choose) = (p,t) := ok.inj h.choose_spec x rfl
  rw [index,dite_eq_left h,show h.choose = t from congrArg Prod.snd e]

theorem index_le (ok : Roots.Valid a v i j E) (p : ℕ) : index E p ≤ a.b.k := by
  by_cases h : ∃ t, (p,t) ∈ E
  · obtain ⟨t,x⟩ := h
    rw [indexAt ok x]
    exact mem_range.mp (mem_sdiff.mp (ok.mem _ x).2).1
  rw [index,dite_eq_right h]
  exact Nat.zero_le _

theorem supportPrime (ok : Roots.Valid a v i j E) :
    ∀ p ∈ E.image Prod.fst, Nat.Prime p := by
  intro p hp
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  exact ok.pr _ hx

theorem free (ok : Roots.Valid a v i j E) : Squarefree (auxMod E) := by
  have h := supportPrime ok
  unfold auxMod
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp r hr ne => ?_)
    fun _ hp => (h _ hp).squarefree
  exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (h _ hp) (h _ hr)).mpr ne)

theorem inSupport (ok : Roots.Valid a v i j E) :
    p ∈ (auxMod E).primeFactors ↔ ∃ t, (p,t) ∈ E := by
  rw [auxMod,Nat.primeFactors_prod (supportPrime ok)]
  constructor
  · intro h
    obtain ⟨⟨l,t⟩,z,e⟩ := mem_image.mp h
    change l = p at e
    subst l
    exact ⟨t,z⟩
  rintro ⟨t,z⟩
  exact mem_image.mpr ⟨(p,t),z,rfl⟩

theorem recorded (ok : Roots.Valid a v i j E) :
    (p,t) ∈ E ↔ p ∈ (auxMod E).primeFactors ∧ index E p = t+1 := by
  refine ⟨fun x => ⟨(inSupport ok).mpr ⟨t,x⟩,indexAt ok x⟩,?_⟩
  rintro ⟨hp,eq⟩
  obtain ⟨l,x⟩ := (inSupport ok).mp hp
  have e : l = t := Nat.succ.inj ((indexAt ok x).symm.trans eq)
  exact e ▸ x

theorem index_zero (ok : Roots.Valid a v i j E) (hp : p ∉ (auxMod E).primeFactors) :
    index E p = 0 := by
  rw [index,dite_eq_right (fun e => hp ((inSupport ok).mpr e))]

theorem root (u : AuxClass a i j E b) (x : (p,t) ∈ E) :
    a.b.c i*b + a.b.h t ≡ a.b.h i [MOD p] := by
  let z := Nat.chineseRemainder u.free (a.b.T i a.b.r) b
  have h := ((u.gate z.1).mpr z.2).2.1 (p,t) x
  have e : p ∣ auxMod E :=
    dvd_prod_of_mem (fun l => l) (mem_image.mpr ⟨(p,t),x,rfl⟩)
  exact (((z.2.2.symm.of_dvd e).mul_left (a.b.c i)).add_right (a.b.h t)).trans h

theorem samePrime (ok₁ : Roots.Valid a v i j E₁) (ok₂ : Roots.Valid a v i j E₂)
    (u₁ : AuxClass a i j E₁ b₁) (u₂ : AuxClass a i j E₂ b₂)
    (h₁ : p ∈ (auxMod E₁).primeFactors) (h₂ : p ∈ (auxMod E₂).primeFactors)
    (eq : index E₁ p = index E₂ p) :
    a.b.c i*b₁ ≡ a.b.c i*b₂ [MOD p] := by
  obtain ⟨t,x⟩ := (inSupport ok₁).mp h₁
  have y : (p,t) ∈ E₂ := (recorded ok₂).mpr ⟨h₂,eq.symm.trans (indexAt ok₁ x)⟩
  exact Nat.ModEq.add_right_cancel' _ ((root u₁ x).trans (root u₂ y).symm)

/-- Assignment data outside q may differ on either side. -/
theorem sameBase (ok₁ : Roots.Valid a v i j E₁) (ok₂ : Roots.Valid a v i j E₂)
    (u₁ : AuxClass a i j E₁ b₁) (u₂ : AuxClass a i j E₂ b₂)
    (h₁ : q ∣ auxMod E₁) (h₂ : q ∣ auxMod E₂)
    (agree : ∀ p ∈ q.primeFactors, index E₁ p = index E₂ p) :
    a.b.c i*b₁ ≡ a.b.c i*b₂ [MOD q] := by
  have sq : Squarefree q := (free ok₁).squarefree_of_dvd h₁
  have eq : partnerMod q.primeFactors = q := Nat.prod_primeFactors_of_squarefree sq
  rw [← eq,← primes_iff _ _ (fun _ hp => (Nat.mem_primeFactors.mp hp).1)]
  intro p hp
  obtain ⟨pr,e,_⟩ := Nat.mem_primeFactors.mp hp
  exact samePrime ok₁ ok₂ u₁ u₂
    (Nat.mem_primeFactors.mpr ⟨pr,e.trans h₁,(free ok₁).ne_zero⟩)
    (Nat.mem_primeFactors.mpr ⟨pr,e.trans h₂,(free ok₂).ne_zero⟩) (agree _ hp)

/-- The reverse implication uses injectivity of the genuine transformed
roots at each actual auxiliary prime. -/
theorem sameIndex (s : Genuine a.b v) (hi : i ∈ a.test.labels)
    (ok₁ : Roots.Valid a v i j E₁) (ok₂ : Roots.Valid a v i j E₂)
    (u₁ : AuxClass a i j E₁ b₁) (u₂ : AuxClass a i j E₂ b₂)
    (h₁ : p ∈ (auxMod E₁).primeFactors) (h₂ : p ∈ (auxMod E₂).primeFactors)
    (base : a.b.c i*b₁ ≡ a.b.c i*b₂ [MOD p]) : index E₁ p = index E₂ p := by
  obtain ⟨x,hx⟩ := (inSupport ok₁).mp h₁
  obtain ⟨y,hy⟩ := (inSupport ok₂).mp h₂
  have tx := ok₁.mem _ hx
  have ty := ok₂.mem _ hy
  have lx : x ∈ range a.b.k := (mem_sdiff.mp tx.2).1
  have ly : y ∈ range a.b.k := (mem_sdiff.mp ty.2).1
  obtain ⟨pr,cut,_⟩ := Rosser.blockSpec.mp tx.1
  obtain ⟨r,inj,spec⟩ := CRT.primeRoots s hi pr cut
  have rx := (spec _ lx).2.2.1 b₂ |>.mp
    (((base.symm.add_right (a.b.h x))).trans (root u₁ hx))
  have ry := ((spec _ ly).2.2.1 b₂).mp (root u₂ hy)
  have e : x=y := inj lx ly
    ((rx.symm.trans ry).eq_of_lt_of_lt (spec _ lx).1 (spec _ ly).1)
  rw [indexAt ok₁ hx,indexAt ok₂ hy,e]

theorem sameAssignment (s : Genuine a.b v) (hi : i ∈ a.test.labels)
    (ok₁ : Roots.Valid a v i j E₁) (ok₂ : Roots.Valid a v i j E₂)
    (u₁ : AuxClass a i j E₁ b₁) (u₂ : AuxClass a i j E₂ b₂)
    (h₁ : auxMod E₁ = q*d) (h₂ : auxMod E₂ = q*d)
    (base : a.b.c i*b₁ ≡ a.b.c i*b₂ [MOD q])
    (agree : ∀ p ∈ d.primeFactors, index E₁ p = index E₂ p) : E₁ = E₂ := by
  have same : (auxMod E₁).primeFactors = (auxMod E₂).primeFactors := by rw [h₁,h₂]
  have dp : d ≠ 0 := by
    have h := (free ok₁).ne_zero
    rw [h₁] at h
    exact right_ne_zero_of_mul h
  have all (p : ℕ) (hp : p ∈ (auxMod E₁).primeFactors) :
      index E₁ p = index E₂ p := by
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
    rw [h₁] at dv
    rcases pr.dvd_mul.mp dv with t|t
    · exact sameIndex s hi ok₁ ok₂ u₁ u₂ hp (same ▸ hp) (base.of_dvd t)
    exact agree p (Nat.mem_primeFactors.mpr ⟨pr,t,dp⟩)
  ext ⟨p,t⟩
  rw [recorded ok₁,recorded ok₂,← same]
  exact and_congr_right fun hp => by rw [all p hp]

#print axioms index_le
#print axioms free
#print axioms sameBase
#print axioms sameIndex
#print axioms sameAssignment
end LabelCount
end Gap287.G41.Double
