import Moldavanskii1163.Statement
import Moldavanskii1163.Core
import Moldavanskii1163.Torsion
import Moldavanskii1163.Root

/-!
# Kourovka 11.63, second form: hypotheses for an arbitrary generating set, no Kurosh

This is "Option B" of `docs/PLAN.md` §3.1.  The main theorem `answer` (`Final.lean`) uses the
Karrass–Magnus–Solitar theorem (C1) and Lyndon's identity theorem (C3) in the form quoted in
`docs/proof.zh.md` §1 — finite generating set, cyclically reduced relator root — and therefore
needs the reduction of §2 of the paper, which costs the Kurosh subgroup theorem (C6) as a
fifth hypothesis.

Both (C1) and (C3) are, however, available in the literature for an **arbitrary** free group
and a root `r` that is merely non-trivial and not a proper power (no cyclic reduction).  With
the hypotheses in that form (`KMSGeneral`, `LyndonIdentityGeneral` below) the reduction of §2
disappears: `Core.core` is already generic in the generating type, and the only combinatorial
input left is root extraction `s = r ^ n` (`exists_root_pow`, proved in `Root.lean`).

`answer'` has four hypotheses: `KMSGeneral`, `RelationModuleSequence`,
`LyndonIdentityGeneral`, `DunwoodySerre`.  `KuroshSubgroup` is not used, and neither are
`Splitting.lean` and `Reduction.lean`.

The two general hypotheses reuse the conclusions `KMSAt`, `LyndonIdentityAt` of
`Hypotheses.lean` verbatim; only the premises on `(X, r)` differ from `KMS`, `LyndonIdentity`.
`KMSGeneral → KMS` and `LyndonIdentityGeneral → LyndonIdentity` are immediate
(`KMSGeneral.kms`, `LyndonIdentityGeneral.lyndonIdentity`): the general forms are the stronger
assumptions, which is why they are kept apart from the main theorem.
-/

namespace Moldavanskii1163

universe u

/-- **(C1′) The Karrass–Magnus–Solitar torsion theorem for an arbitrary free group.**
Let `F` be free on an arbitrary set `X`, `r ∈ F` non-trivial and not a proper power, `n ≥ 1`,
`G = ⟨X | r ^ n⟩`.  Then the image of `r` has order exactly `n` in `G`, and every element of
finite order of `G` is conjugate to a power of the image of `r`.

Differences from `KMS` (`Hypotheses.lean`): no `[Finite X]`, no `IsCycRed r`.  The conclusion
`KMSAt r n` is the same definition.

Sources.  M. Linton, C.-F. Nyberg-Brodda, *The theory of one-relator groups: history and
recent progress*, arXiv:2501.18306, Theorem 2.2.10, where the theorem is stated for an
arbitrary free group `F` and a word `w` that is not a proper power, without assuming `w`
cyclically reduced.  Original: A. Karrass, W. Magnus, D. Solitar, *Elements of finite order in
groups with a single defining relation*, Comm. Pure Appl. Math. 13 (1960) 57–66; "order
exactly `n`": J. Fischer, A. Karrass, D. Solitar, Proc. Amer. Math. Soc. 33 (1972) 297–301,
Theorem 1.

(Dropping "cyclically reduced" changes nothing: if `r = c r' c⁻¹` then `⟨⟨r ^ n⟩⟩ =
⟨⟨r' ^ n⟩⟩`, the two presented groups are the same quotient of `F`, and the images of `r` and
`r'` are conjugate in it.) -/
def KMSGeneral : Prop :=
  ∀ (X : Type u) (r : FreeGroup X) (n : ℕ),
    r ≠ 1 → ¬ IsProperPower r → 1 ≤ n → KMSAt r n

/-- **(C3′) Lyndon's identity theorem for an arbitrary free group.**
Let `F` be free on an arbitrary set `X`, `r ∈ F` non-trivial and not a proper power, `n ≥ 1`,
`R = ⟨⟨r ^ n⟩⟩`, `G = F / R`, `C = ⟨r̄⟩ ≤ G`.  Then `gC ↦ g · (r ^ n)[R, R]` is an isomorphism of
`ℤG`-modules `ℤ[G/C] ≅ R / [R, R]`; as in `LyndonIdentity`, only its injectivity is stated, in
terms of elements (see `docs/HYPOTHESES.md`, (C3)).

Differences from `LyndonIdentity` (`Hypotheses.lean`): no `[Finite X]`, no `IsCycRed r`.  The
conclusion `LyndonIdentityAt r n` is the same definition.

Sources.  I. M. Chiswell, D. J. Collins, J. Huebschmann, *Aspherical group presentations*,
Math. Z. 178 (1981) 1–36, Proposition 1.2 and Theorem 5.6 (arbitrary presentations; a
one-relator presentation whose relator is `r ^ n`, `r` not a proper power, is Cohen–Lyndon
aspherical, and then the relation module is `ℤ[G/C]`).  A. Karrass, D. Solitar, *On a theorem
of Cohen and Lyndon about free bases for normal subgroups*, Canad. J. Math. 24 (1972)
1086–1091, Theorem 2.  Original: R. C. Lyndon, *Cohomology theory of groups with a single
defining relation*, Ann. of Math. (2) 52 (1950) 650–665; D. E. Cohen, R. C. Lyndon, *Free
bases for normal subgroups of free groups*, Trans. Amer. Math. Soc. 108 (1963) 526–537. -/
def LyndonIdentityGeneral : Prop :=
  ∀ (X : Type u) (r : FreeGroup X) (n : ℕ),
    r ≠ 1 → ¬ IsProperPower r → 1 ≤ n → LyndonIdentityAt r n

/-- The general form of (C1) implies the form used by `answer`. -/
theorem KMSGeneral.kms (h : KMSGeneral.{u}) : KMS.{u} :=
  fun X _ r n hr _ hpp hn => h X r n hr hpp hn

/-- The general form of (C3) implies the form used by `answer`. -/
theorem LyndonIdentityGeneral.lyndonIdentity (h : LyndonIdentityGeneral.{u}) :
    LyndonIdentity.{u} :=
  fun X _ r n hr _ hpp hn => h X r n hr hpp hn

/-- The case `n = 1` of (C1′): a one-relator group whose relator is not a proper power is
torsion-free. -/
theorem noTorsion_oneRel_of_kmsGeneral (hKMS : KMSGeneral.{u}) {X : Type u} (r : FreeGroup X)
    (hr : r ≠ 1) (hpp : ¬ IsProperPower r) : NoTorsion (OneRel (r ^ 1)) := by
  intro g hg
  obtain ⟨hord, hconj⟩ := hKMS X r 1 hr hpp le_rfl
  obtain ⟨c, m, rfl⟩ := hconj g hg
  rw [orderOf_eq_one_iff.mp hord]
  simp

/-- **Kourovka Notebook 11.63 has an affirmative answer**, given

* `h₁` (C1′) the Karrass–Magnus–Solitar theorem for an arbitrary free group,
* `h₂` (C2) the relation-module exact sequence,
* `h₃` (C3′) Lyndon's identity theorem for an arbitrary free group,
* `h₄` (C4)+(C7) Dunwoody's theorem combined with Serre's theorem.

Compared with `answer`: (C1) and (C3) are assumed without the restriction to finite generating
sets and cyclically reduced roots, and the Kurosh subgroup theorem is not needed.

Proof.  `s ≠ 1`, since `⟨X | 1⟩` is free.  Write `s = r ^ n` with `r` not a proper power
(`exists_root_pow`).  If `n = 1`, the group is torsion-free by (C1′), contradicting the
hypothesis; so `n ≥ 2`.  The image of `r` has finite order, so `⟨⟨r̄⟩⟩ ≤ N`, and `Core.core`
applies to `H`. -/
theorem answer' (h₁ : KMSGeneral.{u}) (h₂ : RelationModuleSequence.{u})
    (h₃ : LyndonIdentityGeneral.{u}) (h₄ : DunwoodySerre.{u}) : OriginalQuestion.{u} := by
  intro X s ⟨g₀, hg₀, hg₀fin⟩ H hH
  have hs : s ≠ 1 := by
    rintro rfl
    exact hg₀ (noTorsion_oneRel_one g₀ hg₀fin)
  obtain ⟨r, n, hn, hr, hpp, rfl⟩ := exists_root_pow s hs
  have hn2 : 2 ≤ n := by
    by_contra hlt
    obtain rfl : n = 1 := by omega
    exact hg₀ (noTorsion_oneRel_of_kmsGeneral h₁ r hr hpp g₀ hg₀fin)
  refine core h₄ r n hn2 (h₂ X _) (h₃ X r n hr hpp hn) H
    (noTorsion_of_inf_torsionClosure_eq_bot H hH) ?_
  have hle : H ⊓ Subgroup.normalClosure ({oneRelMk (r ^ n) r} : Set (OneRel (r ^ n))) ≤
      H ⊓ torsionClosure (OneRel (r ^ n)) :=
    inf_le_inf_left H (normalClosure_le_torsionClosure (isOfFinOrder_oneRelMk_root r hn))
  rw [hH] at hle
  exact le_bot_iff.mp hle

/-- The isomorphism-invariant form of `answer'`: any group isomorphic to a one-relator group
`⟨X | s⟩`, containing a non-trivial element of finite order. -/
theorem answer'_of_mulEquiv (h₁ : KMSGeneral.{u}) (h₂ : RelationModuleSequence.{u})
    (h₃ : LyndonIdentityGeneral.{u}) (h₄ : DunwoodySerre.{u})
    {G : Type*} [Group G] {X : Type u} (s : FreeGroup X)
    (e : G ≃* PresentedGroup ({s} : Set (FreeGroup X)))
    (htor : ∃ g : G, g ≠ 1 ∧ IsOfFinOrder g)
    (H : Subgroup G) (hH : H ⊓ Subgroup.closure {g | IsOfFinOrder g} = ⊥) :
    IsFreeGroup H := by
  obtain ⟨g, hg, hgfin⟩ := htor
  have hQ : FreeOffTorsion (PresentedGroup ({s} : Set (FreeGroup X))) :=
    answer' h₁ h₂ h₃ h₄ X s
      ⟨e g, fun h => hg (e.map_eq_one_iff.mp h), e.toMonoidHom.isOfFinOrder hgfin⟩
  exact FreeOffTorsion.of_mulEquiv e hQ H hH

end Moldavanskii1163
