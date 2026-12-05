# The hypotheses of `answer`: published statement ↔ Lean text

File: `proof/Moldavanskii1163/Hypotheses.lean` (no `sorry`, no `axiom`; every item is a
`def … : Prop`). The final theorem is

```lean
theorem answer (h₁ : KMS.{u}) (h₂ : RelationModuleSequence.{u}) (h₃ : LyndonIdentity.{u})
    (h₄ : DunwoodySerre.{u}) (h₆ : KuroshSubgroup.{u}) : OriginalQuestion.{u}
```

The numbered inputs refer to the [Chinese proof](proof.zh.md). The [release review](../verification/review.md) provides a separate verification of the torsion-free criterion via Dicks's primary proof.

Conventions used below. A difference is classified as

- **W** (weaker): the Lean hypothesis assumes less than the published theorem;
- **E** (equivalent reformulation): same content, different wording, with the reason;
- **DEVIATION**: the Lean hypothesis contains something that is not literally in the cited
  statement. There are two, both in (C4)+(C7), both announced in the task description; no
  hypothesis is stronger than what the cited sources prove.

## Vocabulary (definitions the hypotheses depend on)

```lean
abbrev OneRel (s : FreeGroup X) : Type u := PresentedGroup ({s} : Set (FreeGroup X))
abbrev relKer (s : FreeGroup X) : Subgroup (FreeGroup X) :=
  Subgroup.normalClosure ({s} : Set (FreeGroup X))
abbrev rootSubgroup (r : FreeGroup X) (n : ℕ) : Subgroup (OneRel (r ^ n)) :=
  Subgroup.zpowers (PresentedGroup.mk ({r ^ n} : Set (FreeGroup X)) r)
def IsProperPower (r : FreeGroup X) : Prop := ∃ (t : FreeGroup X) (k : ℕ), 2 ≤ k ∧ t ^ k = r
def IsCycRed (r : FreeGroup X) : Prop :=
  ∃ L : List (X × Bool), FreeGroup.IsCyclicallyReduced L ∧ FreeGroup.mk L = r
noncomputable def augIdeal (k : Type*) (H : Type*) [CommRing k] [Group H] :
    Ideal (MonoidAlgebra k H) :=
  RingHom.ker (MonoidAlgebra.lift k k H (1 : H →* k))
```

- `IsProperPower`: exponents `k ≥ 2` in `ℕ`; negative exponents are covered by `t ↦ t⁻¹`.
  `1 = 1 ^ 2` is a proper power in this sense, which is harmless because `r ≠ 1` is always a
  separate premise.
- `IsCycRed`: mathlib's `FreeGroup.IsCyclicallyReduced L` is "`L` is reduced and its last and
  first letters do not cancel". Since a reduced word representing `r` is unique, this is the
  usual notion. No `DecidableEq X` is needed.
- `augIdeal k H`: kernel of the augmentation `k[H] → k`, `h ↦ 1`; in mathlib `Ideal R` of a
  non-commutative ring is a left ideal, i.e. a left `R`-submodule of `R`.
  (`Sanity.mem_augIdeal_iff_sum`: it is the set of elements whose coefficients sum to `0`.)

---

## (C1) Karrass–Magnus–Solitar

**Source.** A. Karrass, W. Magnus, D. Solitar, *Elements of finite order in groups with a single
defining relation*, Comm. Pure Appl. Math. 13 (1960) 57–66; Lyndon–Schupp, *Combinatorial Group
Theory*, Ch. IV §5; Linton–Nyberg-Brodda, arXiv:2501.18306, Thm 1.5.1, 2.2.10.

**Published statement (as in proof.md).** Let `F₀` be free on a finite set `X₀`, `r ∈ F₀` a
non-trivial cyclically reduced word that is not a proper power, `n ≥ 1`, `G₀ = ⟨X₀ | rⁿ⟩`. Then
`r̄` has order exactly `n` in `G₀`, and every element of finite order of `G₀` is conjugate to a
power of `r̄`.

**Lean.**

```lean
def KMSAt {X : Type u} (r : FreeGroup X) (n : ℕ) : Prop :=
  orderOf (PresentedGroup.mk ({r ^ n} : Set (FreeGroup X)) r) = n ∧
    ∀ g : OneRel (r ^ n), IsOfFinOrder g →
      ∃ (c : OneRel (r ^ n)) (k : ℕ),
        g = c * PresentedGroup.mk ({r ^ n} : Set (FreeGroup X)) r ^ k * c⁻¹

def KMS : Prop :=
  ∀ (X : Type u) [Finite X] (r : FreeGroup X) (n : ℕ),
    r ≠ 1 → IsCycRed r → ¬ IsProperPower r → 1 ≤ n → KMSAt r n
```

**Differences.**

1. (E) "finite set `X₀`" is `(X : Type u) [Finite X]`, in the universe `u` of the final theorem.
   The published theorem is about sets; every finite type is in bijection with a finite set.
2. (E) Powers `r̄ ^ k` with `k : ℕ` instead of `k ∈ ℤ`: `r̄` has finite order, so the two agree.
3. None otherwise: all four premises of the citation (finite, non-trivial, cyclically reduced,
   not a proper power) are premises of the Lean statement.

**What is actually used.** Only the case `n = 1` ("`⟨X₀ | r⟩` is torsion-free when `r` is not a
proper power"), in `Reduction.noTorsion_oneRel_of_kms`, to show that the exponent is `≥ 2`. The
core argument does not use (C1) at all (see `docs/PLAN.md` §2).

**Sanity lemmas** (`SanityGroup.lean`): `kms_premises` (the premises hold for a generator),
`kms_cyclic_instance` (`KMSAt a n` holds in `⟨a | aⁿ⟩ = ℤ/n`),
`commutator_isCycRed_not_isProperPower`, `not_isProperPower_of`, `isProperPower_pow`.

---

## (C2) The relation-module exact sequence

**Source.** K. S. Brown, *Cohomology of Groups*, Ch. II, Prop. 5.4, together with Fox's
fundamental formula (identification of `ℤG ⊗_{ℤF} I_F` with `⊕ₓ ℤG·eₓ`).

**Published statement (as in proof.md).** Let `G = F/R`, `F` free on `X`, `R ⊴ F`,
`R_ab = R/[R,R]` with `G` acting by conjugation. There is an exact sequence of `ℤG`-modules

    0 → R_ab —κ→ ⊕_{x∈X} ℤG·eₓ —∂₁→ ℤG —ε→ ℤ → 0,

`ε` the augmentation, `∂₁(eₓ) = x̄ − 1`, `κ(w[R,R]) = Σₓ (∂w/∂x)‾ · eₓ`.

**Lean.**

```lean
def RelationModuleSequenceAt {X : Type u} (rels : Set (FreeGroup X)) : Prop :=
  ∀ D : FreeGroup X → (X →₀ MonoidAlgebra ℤ (PresentedGroup rels)),
    (∀ x, D (FreeGroup.of x) = Finsupp.single x 1) →
    (∀ u v, D (u * v) =
      D u + MonoidAlgebra.of ℤ (PresentedGroup rels) (PresentedGroup.mk rels u) • D v) →
    (∀ w ∈ Subgroup.normalClosure rels, D w = 0 →
      w ∈ ⁅Subgroup.normalClosure rels, Subgroup.normalClosure rels⁆) ∧
    (∀ v : X →₀ MonoidAlgebra ℤ (PresentedGroup rels),
      (v.sum fun x a =>
        a * (MonoidAlgebra.of ℤ (PresentedGroup rels) (PresentedGroup.of x) - 1)) = 0 →
      ∃ w ∈ Subgroup.normalClosure rels, D w = v)

def RelationModuleSequence : Prop :=
  ∀ (X : Type u) (rels : Set (FreeGroup X)), RelationModuleSequenceAt rels
```

**Differences.**

1. (E) `R` is written `Subgroup.normalClosure rels` and `G = PresentedGroup rels`. Every normal
   subgroup is the normal closure of itself, so this is the same generality as "`R ⊴ F`".
2. (E) **The module `R_ab` does not appear.** The map `κ` is replaced by the map
   `D : F → ⊕ ℤG·eₓ` restricted to `R`; `[R, R]` is `⁅R, R⁆ ≤ F`. The two clauses say:
   - injectivity of `κ`: `w ∈ R`, `D w = 0` ⟹ `w ∈ [R, R]`;
   - exactness at `⊕ ℤG·eₓ`, the inclusion `ker ∂₁ ⊆ im κ`: `∂₁ v = 0` ⟹ `v = D w` with `w ∈ R`.

   This is equivalent to the corresponding parts of Brown's sequence because
   `κ(w[R,R]) = D w` for `w ∈ R`. No `ℤG`-module structure on `R_ab` has to be trusted.
3. (E) **`D` is quantified universally** over all maps satisfying `D x = eₓ` and
   `D(uv) = D u + ū·D v`. There is exactly one such map, the Fox derivative
   `w ↦ Σₓ (∂w/∂x)‾ eₓ`: existence is `foxD_of`, `foxD_mul` (proved in `Fox.lean`), uniqueness is
   `foxD_unique`. So the statement is neither vacuous nor stronger than the statement about the
   Fox derivative; and the hypothesis does not depend on our definition `foxD`.
4. (W) **Omitted parts** of the sequence, proved in Lean instead of assumed: `∂₁ κ = 0`
   (`d1_foxD`), exactness at `ℤG` (`exists_d1_eq_of_augL_eq_zero`), surjectivity of `ε`
   (`augL_surjective`), `ℤG`-linearity of `κ` (`foxD_conj_of_mem_ker`).
5. (E) `∂₁ v` is spelled out as `Σₓ vₓ·(x̄ − 1)` (`Finsupp.sum`).

**What is used.** The instance `rels = {r ^ n}` only (`ExactInt.lean`:
`mem_commutator_of_foxD_eq_zero`, `exists_foxD_eq_of_d1_eq_zero`, both proved — they are the
check that the hypothesis applies to `foxD`).

**Sanity lemmas** (`SanityFox.lean`): `c2_premises_satisfiable` (proved),
`c2_converse_injectivity` and `c2_converse_exactness` (the two easy converses, i.e. the clauses
are "iff"), `c2_instance_trivial` (`⟨a | a⟩`), `c2_instance_empty`.

---

## (C3) Lyndon's identity theorem

**Source.** R. C. Lyndon, *Cohomology theory of groups with a single defining relation*, Ann.
of Math. (2) 52 (1950) 650–665; D. E. Cohen, R. C. Lyndon, *Free bases for normal subgroups of
free groups*, Trans. AMS 108 (1963) 526–537; Linton–Nyberg-Brodda, Thm 1.4.4, 2.4.1.

**Published statement (as in proof.md).** In the notation of (C1), let `R = ⟨⟨rⁿ⟩⟩`,
`C = ⟨r̄⟩ ≤ G₀`, `σ ∈ R_ab` the class of `rⁿ`. Then `gC ↦ g·σ` is a well-defined isomorphism of
`ℤG₀`-modules `ℤ[G₀/C] ≅ R_ab`.

**Lean.**

```lean
def LyndonIdentityAt {X : Type u} (r : FreeGroup X) (n : ℕ) : Prop :=
  ∀ L : List (FreeGroup X × ℤ),
    (L.map fun p => (p.1 * r ^ n * p.1⁻¹) ^ p.2).prod ∈ ⁅relKer (r ^ n), relKer (r ^ n)⁆ →
    (L.map fun p =>
        Finsupp.single
          (QuotientGroup.mk (s := rootSubgroup r n)
            (PresentedGroup.mk ({r ^ n} : Set (FreeGroup X)) p.1))
          p.2).sum =
      (0 : (OneRel (r ^ n) ⧸ rootSubgroup r n) →₀ ℤ)

def LyndonIdentity : Prop :=
  ∀ (X : Type u) [Finite X] (r : FreeGroup X) (n : ℕ),
    r ≠ 1 → IsCycRed r → ¬ IsProperPower r → 1 ≤ n → LyndonIdentityAt r n
```

In words: if a product `∏ᵢ (uᵢ rⁿ uᵢ⁻¹)^{mᵢ}` lies in `[R, R]`, then `Σᵢ mᵢ·[ūᵢC] = 0` in
`ℤ[G/C]`.

**Differences.**

1. (E/W) **Only injectivity of `Φ : ℤ[G/C] → R_ab`, `gC ↦ g·σ`, is stated**, with elements
   instead of modules. `Φ(Σ mᵢ[ūᵢC])` is the class of `∏ (uᵢ rⁿ uᵢ⁻¹)^{mᵢ}`, and every element of
   `ℤ[G/C]` is of the form `Σ mᵢ[ūᵢC]`; so "`Φ ξ = 0 ⟹ ξ = 0`" is exactly the displayed
   implication. Surjectivity of `Φ` is trivial (`R` is generated by conjugates of `rⁿ`), and
   well-definedness is elementary (`r·rⁿ·r⁻¹ = rⁿ`; `Sanity.lyndon_converse`). Hence
   the Lean statement is equivalent to the cited isomorphism and assumes nothing beyond it.
2. (E) `G/C` is the type of left cosets `OneRel (r ^ n) ⧸ rootSubgroup r n`; `ℤ[G/C]` is
   `(G ⧸ C) →₀ ℤ`.
3. Premises on `(X, r, n)`: identical to (C1) (finite, `r ≠ 1`, cyclically reduced, not a proper
   power, `n ≥ 1`).

This is in fact the form in which the theorem is classically phrased ("identities among
relations": a product of conjugates of `r^{±1}` that is trivial pairs off modulo `R·C`).

**What is used.** `d2_injective_int` (proved from the lemma statements in `ExactInt.lean`).

**Sanity lemmas** (`SanityFox.lean`): `lyndon_converse` (well-definedness, all `(r, n)`),
`lyndon_cyclic_instance` (`⟨a | aⁿ⟩`), `lyndon_fails_for_proper_power` (for `r = a²`, `n = 1`
the conclusion is false — the premise "not a proper power" is doing real work, and the
statement is not accidentally trivial).

---

## (C4) + (C7) Dunwoody and Serre

**Sources.** M. J. Dunwoody, *Accessibility and groups of cohomological dimension one*, Proc.
London Math. Soc. (3) 38 (1979) 193–215; W. Dicks, M. J. Dunwoody, *Groups Acting on Graphs*,
Thm IV.3.13. J.-P. Serre, *Trees*, Ch. I §3.3, Thm 4.

**Published statements (as in proof.md).** (C4) Let `k` be a non-zero commutative ring and `H`
any group. If `cd_k H ≤ 1` then `H` acts on a tree with finite vertex stabilizers (of order
invertible in `k`). (C7) A group acting on a tree without inversion and with trivial vertex
stabilizers is free.

**Lean.**

```lean
def DunwoodySerre : Prop :=
  ∀ (k : Type) [CommRing k] [Nontrivial k] (H : Type u) [Group H],
    (∀ h : H, IsOfFinOrder h → h = 1) →
    Module.Projective (MonoidAlgebra k H) (augIdeal k H) →
    IsFreeGroup H
```

**Differences.**

1. **DEVIATION (combination, permitted by the task description).** (C4) and (C7) are combined
   into the corollary "torsion-free and `cd_k H ≤ 1` ⟹ free". The glue is §7 of the proof:
   finite stabilizers in a torsion-free group are trivial; if `h` inverts an edge then `h²`
   fixes a vertex, so `h² = 1`, so `h = 1`, a contradiction; hence Serre's theorem applies.
   These three lines are *assumed with the hypothesis*, not proved in Lean (mathlib has no
   group actions on trees in the required form). The corollary is itself standard
   (Stallings–Swan for `k = ℤ`, Dunwoody in general).
2. **DEVIATION (choice of definition).** "`cd_k H ≤ 1`" is rendered as "the augmentation ideal
   `I = ker(k[H] → k)` is a projective left `k[H]`-module". Equivalence: `cd_k H` is the
   projective dimension of the trivial module `k` over `k[H]`; from `0 → I → k[H] → k → 0` with
   `k[H]` free, `pd k ≤ 1` iff `I` is projective (Schanuel's lemma; the direction needed here —
   "some projective presentation of `k` has projective kernel ⟹ `I` is projective" — is
   `Homological.projective_ker_of_projective_ker`, proved). We chose this form because it is
   the most elementary one (no derived functors, no choice of resolution, no universe
   quantification over modules), and it is exactly what the Lean proof produces
   (`Core.augIdeal_projective`). *To check in the source*: Dicks–Dunwoody IV.3.13 is, to our
   recollection, stated with "the augmentation ideal `ω_k H` is `kH`-projective" as one of the
   equivalent conditions, in which case this is not a deviation at all.
3. (W) `k : Type` (universe 0) rather than an arbitrary universe; only `k = ZMod p` is used.
4. (E) "torsion-free" is `∀ h, IsOfFinOrder h → h = 1`.

**What is used.** `Core.core`, with `k = ZMod p`, `p` the least prime factor of `n`.

**Sanity lemmas** (`SanityModule.lean`): `dunwoodySerre_trivial_instance` (trivial group: ideal
`0`, group free), `dunwoodySerre_int_instance` (`ℤ`: ideal free of rank one, group free),
`augIdeal_not_projective_C2` (the premise fails for `C₂` over `𝔽₂`: it is a genuine
restriction), `mem_augIdeal_iff_sum`, `of_sub_one_mem_augIdeal` (proved).

---

## (C6) Kurosh

**Source.** The Kurosh subgroup theorem (as in proof.md, no specific edition cited there; e.g.
Lyndon–Schupp, Ch. III §3, or Serre, *Trees*, Ch. I §5.5 — see also the 1934 paper cited in the manuscript).

**Published statement (as in proof.md).** Every subgroup `H` of `A * B` is a free product of a
free group and of subgroups of the form `H ∩ gAg⁻¹`, `H ∩ gBg⁻¹`. Standard corollary: every
element of finite order of `A * B` is conjugate into `A` or `B`.

**Lean.**

```lean
def KuroshSubgroupAt {A B : Type u} [Group A] [Group B] (H : Subgroup (Monoid.Coprod A B)) :
    Prop :=
  ∃ (ι : Type u) (K : ι → Subgroup (Monoid.Coprod A B)),
    (∀ i, IsFreeGroup (K i) ∨
      (∃ g : Monoid.Coprod A B,
        K i = H ⊓ (Monoid.Coprod.inl : A →* Monoid.Coprod A B).range.map
          (MulAut.conj g).toMonoidHom) ∨
      (∃ g : Monoid.Coprod A B,
        K i = H ⊓ (Monoid.Coprod.inr : B →* Monoid.Coprod A B).range.map
          (MulAut.conj g).toMonoidHom)) ∧
    Function.Injective (Monoid.CoprodI.lift fun i => (K i).subtype) ∧
    (Monoid.CoprodI.lift fun i => (K i).subtype).range = H

def KuroshSubgroup : Prop :=
  ∀ (A B : Type u) [Group A] [Group B] (H : Subgroup (Monoid.Coprod A B)), KuroshSubgroupAt H
```

**Differences.**

1. (E) `A * B` is mathlib's `Monoid.Coprod A B`; `gAg⁻¹` is the image of `range inl` under
   `MulAut.conj g` (`x ↦ g x g⁻¹`).
2. (E) "`H` is the free product of the family `(Kᵢ)`" is expressed internally: the canonical
   homomorphism `∗ᵢ Kᵢ → A * B` (mathlib `Monoid.CoprodI.lift` of the inclusions) is injective
   with image `H`.
3. (W) The free factor is one member of the family (a member that "is free"); the theorem's
   extra information (which conjugates occur — double coset representatives — and that there
   is a single free factor) is dropped.
4. (W) The index type is in the universe of `A`, `B` (true for the published theorem: the
   index set is a set of double coset representatives plus one point).
5. (W) **The torsion corollary is not assumed.** What the reduction needs of it — a free
   product of torsion-free groups is torsion-free — is derived in Lean from the subgroup
   theorem applied to a finite cyclic subgroup (`Reduction.noTorsion_coprod`).
6. (W) Only two factors.

**What is used.** `Reduction.isFreeGroup_of_kurosh`, `noTorsion_coprod`,
`freeOffTorsion_coprod`.

**Sanity lemmas** (`SanityGroup.lean`): `kurosh_bot_instance` (`H = 1`, empty family),
`kurosh_inl_instance` (`H = A`, one-element family), `kurosh_top_instance` (`H = A * B`, the
family `{A, B}`).

---

## Not hypotheses

- **(C5) comparison theorem**: proved, by hand and only in the low degrees needed
  (`Homological.exists_retraction`). No derived functors are used anywhere.
- **Nielsen–Schreier** (subgroups of free groups are free), **free groups are torsion-free**,
  **a free product of free groups is free**, **the presentation of a free product**: in mathlib
  (`subgroupIsFreeOfIsFree`, `IsMulTorsionFree (FreeGroup α)`, the `IsFreeGroup` instance on
  `Monoid.CoprodI`, `PresentedGroup.coprodPresentations`).

## Universe remark

All five hypotheses are stated in the universe `u` of the generating type `X` of
`OriginalQuestion.{u}`. The published theorems are universe-agnostic statements about sets, so
`KMS.{u}` etc. hold for every `u`.

## Addendum (2026-12-05, after the skeleton): the general versions used by `answer'`

`FinalGeneral.lean` defines two more hypotheses, used only by the second final theorem `answer'`:

```lean
def KMSGeneral : Prop :=
  ∀ (X : Type u) (r : FreeGroup X) (n : ℕ),
    r ≠ 1 → ¬ IsProperPower r → 1 ≤ n → KMSAt r n

def LyndonIdentityGeneral : Prop :=
  ∀ (X : Type u) (r : FreeGroup X) (n : ℕ),
    r ≠ 1 → ¬ IsProperPower r → 1 ≤ n → LyndonIdentityAt r n
```

They drop `[Finite X]` and `IsCycRed r` from `KMS` and `LyndonIdentity`. Sources that state the results in
this generality: Linton and Nyberg-Brodda, arXiv:2501.18306, Theorem 2.2.10 (torsion theorem for an arbitrary
free group and a non-proper-power `w`; a survey, quoting Karrass–Magnus–Solitar); Chiswell–Collins–Huebschmann,
Math. Z. 178 (1981) 1–36, Proposition 1.2 and Theorem 5.6, and Karrass–Solitar, Canad. J. Math. 24 (1972)
1086–1091, Theorem 2 (Lyndon's statement for arbitrary presentations; both read in the original).
`KMSGeneral → KMS` and `LyndonIdentityGeneral → LyndonIdentity` are proved in Lean. The converse reductions
(finite support and conjugation) are elementary; the paper does the corresponding step with Kurosh in §2.

GPT's final review (2026-12-05) checked all seven hypotheses against the cited theorems and found none
stronger than the literature; it recommends `answer` as the main theorem and `answer'` as a second form.

## Source verification

The project checked (C3) and (C6) in original sources and (C1), (C2) and (C7) in expositions with proofs. For (C4) the release review derives the precise torsion-free implication from Dicks's Almost Stability Theorem, §2 and Remark 2.2. It also gives the scope of access to the original Dunwoody publication. [Detailed derivation](../verification/review.md)
