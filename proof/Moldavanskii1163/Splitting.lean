import Moldavanskii1163.Hypotheses

/-!
# The free splitting `⟨X | s⟩ ≅ ⟨S | t₀⟩ ∗ F(X ∖ S)` (§2, step 2 of the paper)

Only the *existence* of an isomorphism is needed downstream.  Built from mathlib's
`PresentedGroup.equivPresentedGroup`, `PresentedGroup.coprodPresentations` and
`QuotientGroup.quotientMulEquivOfEq`.
-/

namespace Moldavanskii1163

universe u

variable {X : Type u}

/-- Conjugating the relator does not change its normal closure. -/
theorem relKer_conj (c t : FreeGroup X) : relKer (c * t * c⁻¹) = relKer t := by
  apply le_antisymm
  · refine Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr ?_)
    exact Subgroup.normalClosure_normal.conj_mem t
      (Subgroup.subset_normalClosure (Set.mem_singleton t)) c
  · refine Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr ?_)
    have h := (Subgroup.normalClosure_normal (s := ({c * t * c⁻¹} : Set (FreeGroup X)))).conj_mem
      (c * t * c⁻¹) (Subgroup.subset_normalClosure (Set.mem_singleton _)) c⁻¹
    have h' : c⁻¹ * (c * t * c⁻¹) * c⁻¹⁻¹ = t := by group
    rw [h'] at h
    exact h

/-- One-relator groups with the same relator kernel are isomorphic. -/
theorem nonempty_oneRel_mulEquiv_of_relKer_eq {s t : FreeGroup X} (h : relKer s = relKer t) :
    Nonempty (OneRel s ≃* OneRel t) :=
  ⟨QuotientGroup.quotientMulEquivOfEq h⟩

/-- A presented group with no relators is free. -/
theorem nonempty_presentedGroup_empty_mulEquiv (Y : Type u) :
    Nonempty (PresentedGroup (∅ : Set (FreeGroup Y)) ≃* FreeGroup Y) :=
  ⟨(QuotientGroup.quotientMulEquivOfEq Subgroup.normalClosure_empty).trans
    QuotientGroup.quotientBot⟩

/-- Transport of a one-relator presentation along a bijection of the generators. -/
theorem nonempty_oneRel_mulEquiv_of_equiv {Y : Type u} (e : X ≃ Y) (t : FreeGroup X) :
    Nonempty (OneRel t ≃* OneRel (FreeGroup.freeGroupCongr e t)) := by
  have h := PresentedGroup.equivPresentedGroup ({t} : Set (FreeGroup X)) e
  rw [Set.image_singleton] at h
  exact ⟨h⟩

/-- If the relator only involves letters from `S`, the one-relator group splits off the free
group on the remaining letters. -/
theorem nonempty_splitting_of_map (S : Set X) (t₀ : FreeGroup S) :
    Nonempty (OneRel (FreeGroup.map Subtype.val t₀) ≃*
      Monoid.Coprod (OneRel t₀) (FreeGroup ↥(Sᶜ : Set X))) := by
  classical
  -- move the generators along `X ≃ S ⊕ Sᶜ`
  obtain ⟨e₁⟩ := nonempty_oneRel_mulEquiv_of_equiv (Equiv.Set.sumCompl S).symm
    (FreeGroup.map Subtype.val t₀)
  have hrel : FreeGroup.freeGroupCongr (Equiv.Set.sumCompl S).symm
      (FreeGroup.map Subtype.val t₀) = FreeGroup.map Sum.inl t₀ := by
    have hfun : (⇑(Equiv.Set.sumCompl S).symm ∘ Subtype.val : ↥S → ↥S ⊕ ↥(Sᶜ : Set X)) =
        Sum.inl := by
      funext x
      exact Equiv.Set.sumCompl_symm_apply_of_mem x.2
    rw [FreeGroup.freeGroupCongr_apply, FreeGroup.map.comp, hfun]
  -- the presentation of a free product
  have e₂ := PresentedGroup.coprodPresentations ({t₀} : Set (FreeGroup S))
    (∅ : Set (FreeGroup ↥(Sᶜ : Set X)))
  rw [Set.image_singleton, Set.image_empty, Set.union_empty, ← hrel] at e₂
  obtain ⟨e₃⟩ := nonempty_presentedGroup_empty_mulEquiv ↥(Sᶜ : Set X)
  exact ⟨(e₁.trans e₂).trans (MulEquiv.coprodCongr (MulEquiv.refl _) e₃)⟩

/-- **§2 step 2.**  `⟨X | c t c⁻¹⟩ ≅ ⟨S | t₀⟩ ∗ F(X ∖ S)` when `t` is the image of
`t₀ ∈ F(S)`. -/
theorem nonempty_splitting (S : Set X) (t₀ : FreeGroup S) (c s : FreeGroup X)
    (hs : s = c * FreeGroup.map Subtype.val t₀ * c⁻¹) :
    Nonempty (OneRel s ≃* Monoid.Coprod (OneRel t₀) (FreeGroup ↥(Sᶜ : Set X))) := by
  obtain ⟨e₁⟩ := nonempty_oneRel_mulEquiv_of_relKer_eq (hs ▸ relKer_conj c _ :
    relKer s = relKer (FreeGroup.map Subtype.val t₀))
  obtain ⟨e₂⟩ := nonempty_splitting_of_map S t₀
  exact ⟨e₁.trans e₂⟩

end Moldavanskii1163
