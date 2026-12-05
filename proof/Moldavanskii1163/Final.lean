import Moldavanskii1163.Core
import Moldavanskii1163.Reduction

/-!
# Kourovka 11.63: the answer is affirmative

`answer` derives `OriginalQuestion` from the five published theorems stated in
`Hypotheses.lean`.  The proofs in this file are complete; they depend on `core`
(`Core.lean`) and `reduction` (`Reduction.lean`).
-/

namespace Moldavanskii1163

universe u v

/-- The theorem for a finite generating set and relator `r ^ n` in standard form, `n ≥ 2`:
from (C2), (C3), (C4)+(C7). -/
theorem finite_case (hC2 : RelationModuleSequence.{u}) (hL : LyndonIdentity.{u})
    (hDS : DunwoodySerre.{u}) : FiniteCase.{u} := by
  intro X₀ _ r n hr hcyc hpp hn H hH
  refine core hDS r n hn (hC2 X₀ _) (hL X₀ r n hr hcyc hpp (by omega)) H
    (noTorsion_of_inf_torsionClosure_eq_bot H hH) ?_
  have hle : H ⊓ Subgroup.normalClosure ({oneRelMk (r ^ n) r} : Set (OneRel (r ^ n))) ≤
      H ⊓ torsionClosure (OneRel (r ^ n)) :=
    inf_le_inf_left H
      (normalClosure_le_torsionClosure (isOfFinOrder_oneRelMk_root r (by omega)))
  rw [hH] at hle
  exact le_bot_iff.mp hle

/-- **Kourovka Notebook 11.63 has an affirmative answer**, given

* `h₁` (C1) the Karrass–Magnus–Solitar theorem on elements of finite order,
* `h₂` (C2) the relation-module exact sequence,
* `h₃` (C3) Lyndon's identity theorem,
* `h₄` (C4)+(C7) Dunwoody's theorem combined with Serre's theorem,
* `h₆` (C6) the Kurosh subgroup theorem.

(The comparison theorem (C5) of the paper is proved in `Homological.lean`.) -/
theorem answer (h₁ : KMS.{u}) (h₂ : RelationModuleSequence.{u}) (h₃ : LyndonIdentity.{u})
    (h₄ : DunwoodySerre.{u}) (h₆ : KuroshSubgroup.{u}) : OriginalQuestion.{u} :=
  reduction h₁ h₆ (finite_case h₂ h₃ h₄)

/-- The isomorphism-invariant form: any group isomorphic to a one-relator group
`⟨X | s⟩`, containing a non-trivial element of finite order. -/
theorem answer_of_mulEquiv (h₁ : KMS.{u}) (h₂ : RelationModuleSequence.{u})
    (h₃ : LyndonIdentity.{u}) (h₄ : DunwoodySerre.{u}) (h₆ : KuroshSubgroup.{u})
    {G : Type v} [Group G] {X : Type u} (s : FreeGroup X)
    (e : G ≃* PresentedGroup ({s} : Set (FreeGroup X)))
    (htor : ∃ g : G, g ≠ 1 ∧ IsOfFinOrder g)
    (H : Subgroup G) (hH : H ⊓ Subgroup.closure {g | IsOfFinOrder g} = ⊥) :
    IsFreeGroup H := by
  obtain ⟨g, hg, hgfin⟩ := htor
  have hQ : FreeOffTorsion (PresentedGroup ({s} : Set (FreeGroup X))) :=
    answer h₁ h₂ h₃ h₄ h₆ X s
      ⟨e g, fun h => hg (e.map_eq_one_iff.mp h), e.toMonoidHom.isOfFinOrder hgfin⟩
  exact FreeOffTorsion.of_mulEquiv e hQ H hH

end Moldavanskii1163
