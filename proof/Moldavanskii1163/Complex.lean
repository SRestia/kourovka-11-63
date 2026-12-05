import Moldavanskii1163.Hypotheses
import Moldavanskii1163.Fox
import Moldavanskii1163.RepModule

/-!
# The two complexes and the chain map (over an arbitrary commutative ring `k`)

For `G = ⟨X | r ^ n⟩`, `C = ⟨r̄⟩ ≤ G`, `Γ = ⟨X | r⟩` and `π : G → Γ` we define the `k`-linear
maps

```
𝒞 :  k[G/C] --d2--> ⊕ₓ k[G]·eₓ --d1--> k[G] --augL--> k
                        | phi1            | phi0
𝒟 :                 ⊕ₓ k[Γ]·eₓ --d1--> k[Γ] --augL--> k
```

`d2 [gC] = g • relVec`, where `relVec = ∑ₓ (∂(rⁿ)/∂x)‾ eₓ`.  This file contains the definitions
and every identity that holds over an arbitrary `k`:  `𝒞` and `𝒟` are complexes, `𝒞` is exact at
`k[G]` and at `k`, `phi` is a chain map, and `phi1 ∘ d2 = 0` as soon as `n = 0` in `k`.

Exactness of `𝒞` at `⊕ k[G]·eₓ` and injectivity of `d2` are in `ExactInt.lean` (over `ℤ`, from
the hypotheses (C2) and (C3)) and `ExactModP.lean` (over `ZMod p`).
-/

namespace Moldavanskii1163

open MonoidAlgebra

universe u

variable {X : Type u}

/-! ### The presentation map -/

/-- The quotient map `F(X) → ⟨X | s⟩`. -/
abbrev oneRelMk (s : FreeGroup X) : FreeGroup X →* OneRel s :=
  PresentedGroup.mk ({s} : Set (FreeGroup X))

theorem oneRelMk_surjective (s : FreeGroup X) : Function.Surjective (oneRelMk s) :=
  PresentedGroup.mk_surjective _

@[simp]
theorem oneRelMk_self (s : FreeGroup X) : oneRelMk s s = 1 :=
  PresentedGroup.one_of_mem (Set.mem_singleton s)

theorem oneRelMk_eq_one_iff (s w : FreeGroup X) : oneRelMk s w = 1 ↔ w ∈ relKer s :=
  PresentedGroup.mk_eq_one_iff

theorem oneRelMk_root_pow (r : FreeGroup X) (n : ℕ) : oneRelMk (r ^ n) r ^ n = 1 := by
  rw [← map_pow, oneRelMk_self]

theorem lift_of_eq_mk (rels : Set (FreeGroup X)) :
    FreeGroup.lift (fun x => (PresentedGroup.of x : PresentedGroup rels)) =
      PresentedGroup.mk rels := by
  ext x
  simp [PresentedGroup.of]

/-! ### Generic facts about `d1` and the augmentation -/

section Generic

variable (k : Type*) [CommRing k] {G : Type*} [Group G]

private theorem augL_one_aux : augL k G (1 : MonoidAlgebra k G) = 1 := by
  rw [← map_one (MonoidAlgebra.of k G), augL_of]

/-- `ε ∘ ∂₁ = 0`. -/
theorem augL_d1 (q : FreeGroup X →* G) (v : X →₀ MonoidAlgebra k G) :
    augL k G (d1 k q v) = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add v w hv hw => rw [map_add, map_add, hv, hw, add_zero]
  | single x a =>
    rw [d1, Finsupp.linearCombination_single, smul_eq_mul, augL_mul, map_sub, augL_of, augL_one_aux,
      sub_self, mul_zero]

/-- Exactness at `k[G]`: the augmentation ideal is the image of `∂₁` (when `q` is onto). -/
theorem exists_d1_eq_of_augL_eq_zero (q : FreeGroup X →* G) (hq : Function.Surjective q)
    (a : MonoidAlgebra k G) (ha : augL k G a = 0) : ∃ v, d1 k q v = a := by
  have key : ∀ a : MonoidAlgebra k G,
      ∃ v, d1 k q v = a - augL k G a • (1 : MonoidAlgebra k G) := by
    intro a
    induction a using MonoidAlgebra.induction_on with
    | of g =>
      obtain ⟨u, rfl⟩ := hq g
      exact ⟨foxD k q u, by rw [d1_foxD, augL_of, one_smul]⟩
    | add x y hx hy =>
      obtain ⟨v, hv⟩ := hx
      obtain ⟨w, hw⟩ := hy
      exact ⟨v + w, by rw [map_add, hv, hw, map_add, add_smul]; abel⟩
    | smul c x hx =>
      obtain ⟨v, hv⟩ := hx
      exact ⟨c • v, by rw [d1_smul_coeff, hv, map_smul, smul_sub, smul_eq_mul, mul_smul]⟩
  obtain ⟨v, hv⟩ := key a
  exact ⟨v, by rw [hv, ha, zero_smul, sub_zero]⟩

end Generic

/-! ### The complex `𝒞` of `G = ⟨X | r ^ n⟩` -/

section Complex

variable (k : Type*) [CommRing k] (r : FreeGroup X) (n : ℕ)

/-- The relator vector `∑ₓ (∂(rⁿ)/∂x)‾ eₓ ∈ ⊕ₓ k[G]·eₓ`. -/
noncomputable def relVec : X →₀ MonoidAlgebra k (OneRel (r ^ n)) :=
  foxD k (oneRelMk (r ^ n)) (r ^ n)

/-- The boundary map `∂₂ : k[G/C] → ⊕ₓ k[G]·eₓ`, `[gC] ↦ g • relVec`.  (Defined with a choice of
coset representatives; `d2_single` shows that the choice does not matter.) -/
noncomputable def d2 :
    ((OneRel (r ^ n) ⧸ rootSubgroup r n) →₀ k) →ₗ[k] (X →₀ MonoidAlgebra k (OneRel (r ^ n))) :=
  Finsupp.linearCombination k fun c =>
    MonoidAlgebra.of k (OneRel (r ^ n)) (Quotient.out c) • relVec k r n

/-- `∂(rⁿ)/∂x = (1 + r + ⋯ + rⁿ⁻¹) ∂r/∂x`. -/
theorem relVec_eq :
    relVec k r n =
      (∑ i ∈ Finset.range n, MonoidAlgebra.of k (OneRel (r ^ n)) (oneRelMk (r ^ n) r) ^ i) •
        foxD k (oneRelMk (r ^ n)) r :=
  foxD_pow _ r n

/-- `r̄ᵐ • relVec = relVec` for every integer `m`. -/
theorem root_zpow_smul_relVec (m : ℤ) :
    MonoidAlgebra.of k (OneRel (r ^ n)) (oneRelMk (r ^ n) r ^ m) • relVec k r n =
      relVec k r n := by
  have hc : r ^ m * r ^ n * (r ^ m)⁻¹ = r ^ n := by
    rw [(((Commute.refl r).zpow_left m).pow_right n).eq, mul_inv_cancel_right]
  rw [← map_zpow, relVec, ← foxD_conj_of_mem_ker _ _ (oneRelMk_self (r ^ n)), hc]

/-- `r̄ • relVec = relVec`: this is why `d2` is well defined on cosets of `C = ⟨r̄⟩`. -/
theorem root_smul_relVec :
    MonoidAlgebra.of k (OneRel (r ^ n)) (oneRelMk (r ^ n) r) • relVec k r n = relVec k r n := by
  simpa using root_zpow_smul_relVec k r n 1

theorem d2_single (g : OneRel (r ^ n)) (a : k) :
    d2 k r n (Finsupp.single (QuotientGroup.mk (s := rootSubgroup r n) g) a) =
      a • (MonoidAlgebra.of k (OneRel (r ^ n)) g • relVec k r n) := by
  obtain ⟨⟨c, m, rfl⟩, hc⟩ := QuotientGroup.mk_out_eq_mul (rootSubgroup r n) g
  rw [d2, Finsupp.linearCombination_single]
  congr 1
  change MonoidAlgebra.of k (OneRel (r ^ n))
      (Quotient.out (QuotientGroup.mk (s := rootSubgroup r n) g)) • relVec k r n = _
  rw [hc, map_mul, mul_smul]
  exact congrArg _ (root_zpow_smul_relVec k r n m)

theorem d1_relVec : d1 k (oneRelMk (r ^ n)) (relVec k r n) = 0 := by
  rw [relVec, d1_foxD, oneRelMk_self, map_one, sub_self]

/-- `∂₁ ∘ ∂₂ = 0`. -/
theorem d1_d2 (c : (OneRel (r ^ n) ⧸ rootSubgroup r n) →₀ k) :
    d1 k (oneRelMk (r ^ n)) (d2 k r n c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add v w hv hw => rw [map_add, map_add, hv, hw, add_zero]
  | single c a =>
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
    rw [d2_single, d1_smul_coeff, map_smul, d1_relVec, smul_zero, smul_zero]

end Complex

/-! ### The projection `π : G → Γ` and the chain map -/

section ChainMap

variable (k : Type*) [CommRing k] (r : FreeGroup X) (n : ℕ)

/-- The projection `π : ⟨X | r ^ n⟩ → ⟨X | r⟩`, the identity on generators. -/
noncomputable def oneRelProj : OneRel (r ^ n) →* OneRel r :=
  PresentedGroup.toGroup (f := fun x => (PresentedGroup.of x : OneRel r)) (by
    intro s hs
    rw [Set.mem_singleton_iff] at hs
    subst hs
    rw [lift_of_eq_mk, map_pow, PresentedGroup.one_of_mem (Set.mem_singleton r), one_pow])

@[simp]
theorem oneRelProj_mk (w : FreeGroup X) : oneRelProj r n (oneRelMk (r ^ n) w) = oneRelMk r w := by
  have h : (oneRelProj r n).comp (oneRelMk (r ^ n)) = oneRelMk r := by
    ext x
    rw [MonoidHom.comp_apply, oneRelProj]
    exact PresentedGroup.toGroup.of _
  exact DFunLike.congr_fun h w

theorem oneRelProj_comp_mk : (oneRelProj r n).comp (oneRelMk (r ^ n)) = oneRelMk r :=
  MonoidHom.ext (oneRelProj_mk r n)

theorem oneRelProj_surjective : Function.Surjective (oneRelProj r n) := by
  intro y
  obtain ⟨w, rfl⟩ := oneRelMk_surjective r y
  exact ⟨oneRelMk (r ^ n) w, oneRelProj_mk r n w⟩

@[simp]
theorem oneRelProj_root : oneRelProj r n (oneRelMk (r ^ n) r) = 1 := by
  rw [oneRelProj_mk, oneRelMk_self]

/-- `ker π = ⟨⟨r̄⟩⟩`. -/
theorem ker_oneRelProj :
    (oneRelProj r n).ker =
      Subgroup.normalClosure ({oneRelMk (r ^ n) r} : Set (OneRel (r ^ n))) := by
  apply le_antisymm
  · intro g hg
    obtain ⟨w, rfl⟩ := oneRelMk_surjective (r ^ n) g
    rw [MonoidHom.mem_ker, oneRelProj_mk, oneRelMk_eq_one_iff] at hg
    have h := Subgroup.map_normalClosure ({r} : Set (FreeGroup X)) (oneRelMk (r ^ n))
      (oneRelMk_surjective (r ^ n))
    rw [Set.image_singleton] at h
    rw [← h]
    exact Subgroup.mem_map_of_mem _ hg
  · refine Subgroup.normalClosure_le_normal ?_
    rintro g hg
    rw [Set.mem_singleton_iff] at hg
    subst hg
    exact oneRelProj_root r n

/-- `φ₀ = π : k[G] → k[Γ]`. -/
noncomputable def phi0 : MonoidAlgebra k (OneRel (r ^ n)) →ₗ[k] MonoidAlgebra k (OneRel r) :=
  MonoidAlgebra.mapDomainLinearMap k k (oneRelProj r n)

/-- `φ₁ : ⊕ₓ k[G]·eₓ → ⊕ₓ k[Γ]·eₓ`, coefficientwise `π`. -/
noncomputable def phi1 :
    (X →₀ MonoidAlgebra k (OneRel (r ^ n))) →ₗ[k] (X →₀ MonoidAlgebra k (OneRel r)) :=
  Finsupp.mapRange.linearMap (phi0 k r n)

theorem phi0_apply (a : MonoidAlgebra k (OneRel (r ^ n))) :
    phi0 k r n a = MonoidAlgebra.mapDomainRingHom k (oneRelProj r n) a :=
  rfl

theorem phi0_of (g : OneRel (r ^ n)) :
    phi0 k r n (MonoidAlgebra.of k _ g) = MonoidAlgebra.of k _ (oneRelProj r n g) := by
  rw [phi0_apply, fox_mapDomainRingHom_of]

theorem phi0_mul (a b : MonoidAlgebra k (OneRel (r ^ n))) :
    phi0 k r n (a * b) = phi0 k r n a * phi0 k r n b := by
  rw [phi0_apply, phi0_apply, phi0_apply, map_mul]

theorem phi1_smul (a : MonoidAlgebra k (OneRel (r ^ n)))
    (v : X →₀ MonoidAlgebra k (OneRel (r ^ n))) :
    phi1 k r n (a • v) = phi0 k r n a • phi1 k r n v := by
  ext x : 1
  simp only [phi1, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply, Finsupp.smul_apply,
    smul_eq_mul, phi0_mul]

/-- `ε ∘ φ₀ = ε`. -/
theorem augL_phi0 (a : MonoidAlgebra k (OneRel (r ^ n))) :
    augL k (OneRel r) (phi0 k r n a) = augL k (OneRel (r ^ n)) a := by
  induction a using MonoidAlgebra.induction_on with
  | of g => rw [phi0_of, augL_of, augL_of]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | smul c x hx => rw [map_smul, map_smul, map_smul, hx]

/-- `δ₁ ∘ φ₁ = φ₀ ∘ ∂₁`. -/
theorem d1_phi1 (v : X →₀ MonoidAlgebra k (OneRel (r ^ n))) :
    d1 k (oneRelMk r) (phi1 k r n v) = phi0 k r n (d1 k (oneRelMk (r ^ n)) v) := by
  have h := d1_mapRange_mapDomain (k := k) (oneRelMk (r ^ n)) (oneRelProj r n) v
  rw [oneRelProj_comp_mk] at h
  exact h

/-- `φ₁(relVec) = n • ∑ₓ (∂r/∂x)‾ eₓ`: every 2-cell of `G` covers the 2-cell of `Γ` with
degree `n`. -/
theorem phi1_relVec : phi1 k r n (relVec k r n) = (n : k) • foxD k (oneRelMk r) r := by
  have h := mapRange_foxD_mapDomain (k := k) (oneRelMk (r ^ n)) (oneRelProj r n) (r ^ n)
  rw [oneRelProj_comp_mk] at h
  have h2 : foxD k (oneRelMk r) (r ^ n) = (n : k) • foxD k (oneRelMk r) r := by
    rw [foxD_pow, oneRelMk_self, map_one]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  rw [← h2, ← h]
  rfl

/-- **The degree-two component of the chain map vanishes modulo `n`**: if `n = 0` in `k`, then
`φ₁ ∘ ∂₂ = 0`. -/
theorem phi1_d2 (hn : (n : k) = 0) (c : (OneRel (r ^ n) ⧸ rootSubgroup r n) →₀ k) :
    phi1 k r n (d2 k r n c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add v w hv hw => rw [map_add, map_add, hv, hw, add_zero]
  | single c a =>
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
    rw [d2_single, map_smul, phi1_smul, phi1_relVec, hn, zero_smul, smul_zero, smul_zero]

end ChainMap

end Moldavanskii1163
