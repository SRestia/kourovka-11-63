import Moldavanskii1163.Hypotheses

/-!
# Sanity checks for the hypotheses: (C1) Karrass–Magnus–Solitar and (C6) Kurosh

For every hypothesis of `Hypotheses.lean` the files `Sanity*.lean` record at least one lemma
showing that its premises are satisfiable and that it says the expected thing in a trivial
instance, plus the "easy converse" where there is one.  These lemmas are **not used** by
`answer`; they guard against a hypothesis being vacuous or inconsistent by accident.

Everything in this file is proved.
-/

namespace Moldavanskii1163

namespace Sanity

open MonoidAlgebra

universe u

/-! ### Vocabulary -/

theorem isProperPower_pow {X : Type u} (t : FreeGroup X) {k : ℕ} (hk : 2 ≤ k) :
    IsProperPower (t ^ k) :=
  ⟨t, k, hk, rfl⟩

/-- A generator is not a proper power. -/
theorem not_isProperPower_of {X : Type u} (x : X) : ¬ IsProperPower (FreeGroup.of x) := by
  rintro ⟨t, k, hk, h⟩
  -- the total exponent sum `F(X) → ℤ` sends `of x` to `1`, which is not divisible by `k ≥ 2`
  have h1 := congrArg (FreeGroup.lift fun _ : X => Multiplicative.ofAdd (1 : ℤ)) h
  rw [map_pow, FreeGroup.lift_apply_of] at h1
  have h2 := congrArg Multiplicative.toAdd h1
  rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at h2
  have h3 : (k : ℤ) ∣ 1 := Dvd.intro _ h2
  have h4 := Int.eq_one_of_dvd_one (by positivity) h3
  omega

/-- The reduced word of `[a, b] = a b a⁻¹ b⁻¹`. -/
private def commWord : List (Bool × Bool) :=
  [(true, true), (false, true), (true, false), (false, false)]

/-- The word `a b a⁻¹ b⁻¹` is not of the form `c · rᵏ · c⁻¹` (as words) with `k ≥ 2`. -/
private theorem commWord_ne (c r : List (Bool × Bool)) (k : ℕ) (hk : 2 ≤ k)
    (h : c ++ (List.replicate k r).flatten ++ FreeGroup.invRev c = commWord) : False := by
  rcases c with _ | ⟨c1, cs⟩
  · -- no conjugator: `rᵏ = a b a⁻¹ b⁻¹`
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
    rcases r with _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, rs⟩⟩⟩
    · simp [commWord] at h
    · simp [commWord, List.replicate_succ] at h
      exact absurd (h.1.symm.trans h.2.1) (by decide)
    · simp [commWord, List.replicate_succ] at h
      exact absurd (h.1.symm.trans h.2.2.1) (by decide)
    · have hlen := congrArg List.length h
      simp [commWord, List.replicate_succ] at hlen
      omega
  · -- a conjugator `c1 :: cs`: the first and last letters of the word would cancel
    have hhead := congrArg List.head? h
    have hlast := congrArg List.getLast? h
    rw [FreeGroup.invRev_cons, ← List.append_assoc, List.getLast?_append] at hlast
    simp [commWord, FreeGroup.invRev] at hhead hlast
    simp [hhead] at hlast

/-- `[a, b]` is cyclically reduced and not a proper power (a non-cyclic example). -/
theorem commutator_isCycRed_not_isProperPower :
    IsCycRed (FreeGroup.of true * FreeGroup.of false * (FreeGroup.of true)⁻¹ *
        (FreeGroup.of false)⁻¹ : FreeGroup Bool) ∧
      ¬ IsProperPower (FreeGroup.of true * FreeGroup.of false * (FreeGroup.of true)⁻¹ *
        (FreeGroup.of false)⁻¹ : FreeGroup Bool) := by
  have hw : (FreeGroup.of true * FreeGroup.of false * (FreeGroup.of true)⁻¹ *
      (FreeGroup.of false)⁻¹ : FreeGroup Bool) = FreeGroup.mk commWord := rfl
  have hred : FreeGroup.IsCyclicallyReduced commWord := by
    simp [FreeGroup.isCyclicallyReduced_iff, FreeGroup.IsReduced, commWord]
  rw [hw]
  refine ⟨⟨commWord, hred, rfl⟩, ?_⟩
  rintro ⟨t, k, hk, h⟩
  have h1 := congrArg FreeGroup.toWord h
  rw [FreeGroup.toWord_pow,
    FreeGroup.reduceCyclically.reduce_flatten_replicate FreeGroup.isReduced_toWord,
    if_neg (by omega), FreeGroup.toWord_mk, hred.isReduced.reduce_eq] at h1
  exact commWord_ne _ _ k hk h1

/-! ### (C1) Karrass–Magnus–Solitar -/

/-- The premises of (C1) are satisfiable. -/
theorem kms_premises :
    (FreeGroup.of () : FreeGroup Unit) ≠ 1 ∧ IsCycRed (FreeGroup.of () : FreeGroup Unit) ∧
      ¬ IsProperPower (FreeGroup.of () : FreeGroup Unit) :=
  ⟨FreeGroup.of_ne_one (), ⟨[((), true)], FreeGroup.IsCyclicallyReduced.singleton, rfl⟩,
    not_isProperPower_of ()⟩

/-- (C1) holds for `⟨a | aⁿ⟩ = ℤ/n`: the generator has order `n` and every element is a power
of it. -/
theorem kms_cyclic_instance (n : ℕ) (hn : 1 ≤ n) :
    KMSAt (FreeGroup.of () : FreeGroup Unit) n := by
  have hpow : PresentedGroup.mk ({FreeGroup.of () ^ n} : Set (FreeGroup Unit)) (FreeGroup.of ()) ^ n
      = 1 := by
    rw [← map_pow]
    exact PresentedGroup.one_of_mem (Set.mem_singleton _)
  -- the order is exactly `n`: map to `ℤ/n`
  have hrel : ∀ r ∈ ({FreeGroup.of () ^ n} : Set (FreeGroup Unit)),
      FreeGroup.lift (fun _ : Unit => Multiplicative.ofAdd (1 : ZMod n)) r = 1 := by
    intro r hr
    rw [Set.mem_singleton_iff.mp hr, map_pow, FreeGroup.lift_apply_of, ← ofAdd_nsmul,
      nsmul_eq_mul, mul_one, ZMod.natCast_self, ofAdd_zero]
  have hord : orderOf (PresentedGroup.mk ({FreeGroup.of () ^ n} : Set (FreeGroup Unit))
      (FreeGroup.of ())) = n := by
    apply Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hpow)
    have h1 := orderOf_map_dvd (PresentedGroup.toGroup hrel)
      (PresentedGroup.mk ({FreeGroup.of () ^ n} : Set (FreeGroup Unit)) (FreeGroup.of ()))
    have h2 : PresentedGroup.toGroup hrel
        (PresentedGroup.mk ({FreeGroup.of () ^ n} : Set (FreeGroup Unit)) (FreeGroup.of ())) =
        Multiplicative.ofAdd (1 : ZMod n) := PresentedGroup.toGroup.of hrel
    rwa [h2, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one] at h1
  -- every element is a power of the generator
  have hfin : IsOfFinOrder (PresentedGroup.mk ({FreeGroup.of () ^ n} : Set (FreeGroup Unit))
      (FreeGroup.of ())) := isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hpow⟩
  have hmem : ∀ g : OneRel (FreeGroup.of () ^ n : FreeGroup Unit),
      g ∈ Subgroup.zpowers (PresentedGroup.mk ({FreeGroup.of () ^ n} :
        Set (FreeGroup Unit)) (FreeGroup.of ())) := by
    intro g
    obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ g
    induction w using FreeGroup.induction_on with
    | C1 => rw [map_one]; exact Subgroup.one_mem _
    | of x => exact Subgroup.mem_zpowers _
    | inv_of x ih => rw [map_inv]; exact Subgroup.inv_mem _ ih
    | mul a b iha ihb => rw [map_mul]; exact Subgroup.mul_mem _ iha ihb
  refine ⟨hord, fun g _ => ?_⟩
  obtain ⟨k, hk⟩ := hfin.mem_powers_iff_mem_zpowers.mpr (hmem g)
  exact ⟨1, k, by rw [one_mul, inv_one, mul_one]; exact hk.symm⟩

/-! ### (C6) Kurosh -/

/-- Conjugation by `1` does nothing to a subgroup. -/
private theorem map_conj_one {G : Type u} [Group G] (K : Subgroup G) :
    K.map (MulAut.conj (1 : G)).toMonoidHom = K := by
  ext x
  simp [Subgroup.mem_map]

/-- The conclusion of (C6) for `H = ⊥`: the empty family. -/
theorem kurosh_bot_instance (A B : Type u) [Group A] [Group B] :
    KuroshSubgroupAt (⊥ : Subgroup (Monoid.Coprod A B)) := by
  have hone : ∀ x : Monoid.CoprodI fun i : PEmpty.{u + 1} =>
      ↥((fun i => i.elim : PEmpty.{u + 1} → Subgroup (Monoid.Coprod A B)) i), x = 1 := by
    intro x
    induction x using Monoid.CoprodI.induction_on with
    | one => rfl
    | of i m => exact i.elim
    | mul x y hx hy => rw [hx, hy, mul_one]
  refine ⟨PEmpty.{u + 1}, fun i => i.elim, fun i => i.elim, ?_, ?_⟩
  · intro x y _
    rw [hone x, hone y]
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      rw [hone y, map_one]
      exact Subgroup.one_mem _
    · intro hx
      rw [Subgroup.mem_bot.mp hx]
      exact Subgroup.one_mem _

/-- The conclusion of (C6) for `H = A` (the first factor): the one-element family
`{H ∩ 1·A·1⁻¹}`. -/
theorem kurosh_inl_instance (A B : Type u) [Group A] [Group B] :
    KuroshSubgroupAt (Monoid.Coprod.inl : A →* Monoid.Coprod A B).range := by
  refine ⟨PUnit.{u + 1}, fun _ => (Monoid.Coprod.inl : A →* Monoid.Coprod A B).range,
    fun _ => Or.inr (Or.inl ⟨1, by rw [map_conj_one, inf_idem]⟩), ?_, ?_⟩
  · -- the free product of a one-element family is the member itself
    have hleft : Function.LeftInverse
        (Monoid.CoprodI.of (M := fun _ : PUnit.{u + 1} =>
          ↥(Monoid.Coprod.inl : A →* Monoid.Coprod A B).range) (i := PUnit.unit))
        (Monoid.CoprodI.lift (M := fun _ : PUnit.{u + 1} =>
          ↥(Monoid.Coprod.inl : A →* Monoid.Coprod A B).range) fun _ => MonoidHom.id _) := by
      intro x
      induction x using Monoid.CoprodI.induction_on with
      | one => rw [map_one, map_one]
      | of i m => rw [Monoid.CoprodI.lift_of]; rfl
      | mul x y hx hy => rw [map_mul, map_mul, hx, hy]
    have hcomp : (Monoid.CoprodI.lift fun _ : PUnit.{u + 1} =>
        ((Monoid.Coprod.inl : A →* Monoid.Coprod A B).range).subtype) =
        ((Monoid.Coprod.inl : A →* Monoid.Coprod A B).range).subtype.comp
          (Monoid.CoprodI.lift fun _ => MonoidHom.id _) := by
      apply Monoid.CoprodI.ext_hom
      intro i
      ext m
      simp
    rw [hcomp]
    exact (Subgroup.subtype_injective _).comp hleft.injective
  · rw [Monoid.CoprodI.range_eq_iSup]
    simp

/-- The two-element family `{A, B}` of subgroups of `A ∗ B`. -/
private def topFamily (A B : Type u) [Group A] [Group B] :
    ULift.{u} Bool → Subgroup (Monoid.Coprod A B)
  | ⟨true⟩ => (Monoid.Coprod.inl : A →* Monoid.Coprod A B).range
  | ⟨false⟩ => (Monoid.Coprod.inr : B →* Monoid.Coprod A B).range

/-- The conclusion of (C6) for `H = ⊤`: the two-element family `{A, B}`. -/
theorem kurosh_top_instance (A B : Type u) [Group A] [Group B] :
    KuroshSubgroupAt (⊤ : Subgroup (Monoid.Coprod A B)) := by
  -- the inverse of the canonical map `∗ᵢ Kᵢ → A ∗ B`
  let σ : Monoid.Coprod A B →* Monoid.CoprodI fun i => ↥(topFamily A B i) :=
    Monoid.Coprod.lift
      ((Monoid.CoprodI.of (M := fun i => ↥(topFamily A B i)) (i := ⟨true⟩)).comp
        (Monoid.Coprod.inl : A →* Monoid.Coprod A B).rangeRestrict)
      ((Monoid.CoprodI.of (M := fun i => ↥(topFamily A B i)) (i := ⟨false⟩)).comp
        (Monoid.Coprod.inr : B →* Monoid.Coprod A B).rangeRestrict)
  have h1 : ∀ x, σ (Monoid.CoprodI.lift (fun i => (topFamily A B i).subtype) x) = x := by
    intro x
    induction x using Monoid.CoprodI.induction_on with
    | one => rw [map_one, map_one]
    | of i m =>
      rw [Monoid.CoprodI.lift_of]
      obtain ⟨_ | _⟩ := i
      · obtain ⟨_, b, rfl⟩ := m
        exact Monoid.Coprod.lift_apply_inr _ _ b
      · obtain ⟨_, a, rfl⟩ := m
        exact Monoid.Coprod.lift_apply_inl _ _ a
    | mul x y hx hy => rw [map_mul, map_mul, hx, hy]
  have h2 : ∀ y, Monoid.CoprodI.lift (fun i => (topFamily A B i).subtype) (σ y) = y := by
    intro y
    induction y using Monoid.Coprod.induction_on with
    | inl a =>
      exact Monoid.CoprodI.lift_of (fun i => (topFamily A B i).subtype) (i := ⟨true⟩)
        ⟨Monoid.Coprod.inl a, a, rfl⟩
    | inr b =>
      exact Monoid.CoprodI.lift_of (fun i => (topFamily A B i).subtype) (i := ⟨false⟩)
        ⟨Monoid.Coprod.inr b, b, rfl⟩
    | mul x y hx hy => rw [map_mul, map_mul, hx, hy]
  refine ⟨ULift.{u} Bool, topFamily A B, ?_, ?_, ?_⟩
  · rintro ⟨_ | _⟩
    · exact Or.inr (Or.inr ⟨1, by rw [map_conj_one, top_inf_eq]; rfl⟩)
    · exact Or.inr (Or.inl ⟨1, by rw [map_conj_one, top_inf_eq]; rfl⟩)
  · exact Function.LeftInverse.injective (g := σ) h1
  · rw [MonoidHom.range_eq_top]
    exact Function.RightInverse.surjective (g := σ) h2

end Sanity

end Moldavanskii1163
