import Moldavanskii1163.ExactInt

/-!
# Sanity checks for the hypotheses: (C2) relation module and (C3) Lyndon

For every hypothesis of `Hypotheses.lean` the files `Sanity*.lean` record at least one lemma
showing that its premises are satisfiable and that it says the expected thing in a trivial
instance, plus the "easy converse" where there is one.  These lemmas are **not used** by
`answer`; they guard against a hypothesis being vacuous or inconsistent by accident.

Status: every lemma of this file is proved.
-/

namespace Moldavanskii1163

namespace Sanity

open MonoidAlgebra

open scoped commutatorElement

universe u

/-! ### (C2) the relation-module sequence -/

/-- The premises of (C2) are satisfied by the Fox derivative (and by nothing else:
`foxD_unique`). -/
theorem c2_premises_satisfiable {X : Type u} (rels : Set (FreeGroup X)) :
    ∃ D : FreeGroup X → (X →₀ MonoidAlgebra ℤ (PresentedGroup rels)),
      (∀ x, D (FreeGroup.of x) = Finsupp.single x 1) ∧
      ∀ u v, D (u * v) =
        D u + MonoidAlgebra.of ℤ (PresentedGroup rels) (PresentedGroup.mk rels u) • D v :=
  ⟨foxD ℤ (PresentedGroup.mk rels), foxD_of _, foxD_mul _⟩

private theorem foxD_inv_of_mem_ker {X : Type u} {G : Type*} [Group G] (q : FreeGroup X →* G)
    {u : FreeGroup X} (hu : q u = 1) : foxD ℤ q u⁻¹ = -foxD ℤ q u := by
  rw [foxD_inv, hu, inv_one, map_one, one_smul]

/-- The elements of `ker q` with vanishing Fox derivative form a subgroup. -/
private def foxKer {X : Type u} {G : Type*} [Group G] (q : FreeGroup X →* G) :
    Subgroup (FreeGroup X) where
  carrier := {w | q w = 1 ∧ foxD ℤ q w = 0}
  mul_mem' := fun {a b} ha hb =>
    ⟨by rw [map_mul, ha.1, hb.1, one_mul],
      by rw [foxD_mul_of_mem_ker q ha.1, ha.2, hb.2, add_zero]⟩
  one_mem' := ⟨map_one q, foxD_one q⟩
  inv_mem' := fun {a} ha =>
    ⟨by rw [map_inv, ha.1, inv_one], by rw [foxD_inv_of_mem_ker q ha.1, ha.2, neg_zero]⟩

/-- Every element of `F(Unit)` is a power of the generator. -/
private theorem unit_eq_zpow (w : FreeGroup Unit) : ∃ m : ℤ, w = FreeGroup.of () ^ m := by
  induction w using FreeGroup.induction_on with
  | C1 => exact ⟨0, (zpow_zero _).symm⟩
  | of x => exact ⟨1, (zpow_one _).symm⟩
  | inv_of x _ => exact ⟨-1, (zpow_neg_one _).symm⟩
  | mul u v hu hv =>
    obtain ⟨m, rfl⟩ := hu
    obtain ⟨m', rfl⟩ := hv
    exact ⟨m + m', (zpow_add _ _ _).symm⟩

private theorem unit_comm (x y : FreeGroup Unit) : x * y = y * x := by
  obtain ⟨m, rfl⟩ := unit_eq_zpow x
  obtain ⟨m', rfl⟩ := unit_eq_zpow y
  rw [← zpow_add, ← zpow_add, add_comm]

/-- Converse of the first clause of (C2): `κ` is well defined on `R_ab`. -/
theorem c2_converse_injectivity {X : Type u} (rels : Set (FreeGroup X)) (w : FreeGroup X)
    (hw : w ∈ ⁅Subgroup.normalClosure rels, Subgroup.normalClosure rels⁆) :
    foxD ℤ (PresentedGroup.mk rels) w = 0 := by
  have hle : ⁅Subgroup.normalClosure rels, Subgroup.normalClosure rels⁆ ≤
      foxKer (PresentedGroup.mk rels) := by
    rw [Subgroup.commutator_le]
    intro a ha b hb
    have ha1 : PresentedGroup.mk rels a = 1 := PresentedGroup.mk_eq_one_iff.mpr ha
    have hb1 : PresentedGroup.mk rels b = 1 := PresentedGroup.mk_eq_one_iff.mpr hb
    have hab : PresentedGroup.mk rels (a * b) = 1 := by rw [map_mul, ha1, hb1, one_mul]
    have haba : PresentedGroup.mk rels (a * b * a⁻¹) = 1 := by
      rw [map_mul, hab, map_inv, ha1, inv_one, one_mul]
    change PresentedGroup.mk rels ⁅a, b⁆ = 1 ∧ foxD ℤ (PresentedGroup.mk rels) ⁅a, b⁆ = 0
    refine ⟨?_, ?_⟩
    · rw [commutatorElement_def, map_mul, haba, map_inv, hb1, inv_one, one_mul]
    · rw [commutatorElement_def, foxD_mul_of_mem_ker _ haba, foxD_mul_of_mem_ker _ hab,
        foxD_mul_of_mem_ker _ ha1, foxD_inv_of_mem_ker _ ha1, foxD_inv_of_mem_ker _ hb1]
      abel
  exact (hle hw).2

/-- Converse of the second clause of (C2): `im κ ⊆ ker ∂₁`. -/
theorem c2_converse_exactness {X : Type u} (rels : Set (FreeGroup X)) (w : FreeGroup X)
    (hw : w ∈ Subgroup.normalClosure rels) :
    d1 ℤ (PresentedGroup.mk rels) (foxD ℤ (PresentedGroup.mk rels) w) = 0 := by
  rw [d1_foxD, PresentedGroup.mk_eq_one_iff.mpr hw, map_one, sub_self]

/-- (C2) holds for `⟨a | a⟩` (the trivial group): there `D (aᵐ) = m`, `[R, R] = 1` and
`∂₁ = 0`. -/
theorem c2_instance_trivial :
    RelationModuleSequenceAt ({FreeGroup.of ()} : Set (FreeGroup Unit)) := by
  intro D hof hmul
  have hD : D = foxD ℤ (PresentedGroup.mk {FreeGroup.of ()}) := foxD_unique _ D hof hmul
  subst hD
  have ha : PresentedGroup.mk ({FreeGroup.of ()} : Set (FreeGroup Unit)) (FreeGroup.of ()) = 1 :=
    PresentedGroup.one_of_mem (Set.mem_singleton _)
  have hG : ∀ g : PresentedGroup ({FreeGroup.of ()} : Set (FreeGroup Unit)), g = 1 := by
    intro g
    obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ g
    obtain ⟨m, rfl⟩ := unit_eq_zpow w
    rw [map_zpow, ha, one_zpow]
  have hpow : ∀ m : ℤ,
      foxD ℤ (PresentedGroup.mk ({FreeGroup.of ()} : Set (FreeGroup Unit))) (FreeGroup.of () ^ m) =
        m • Finsupp.single () 1 := by
    intro m
    rw [foxD_zpow_of_mem_ker _ ha, foxD_of]
  have haug : augL ℤ (PresentedGroup ({FreeGroup.of ()} : Set (FreeGroup Unit))) 1 = 1 := by
    rw [← map_one (MonoidAlgebra.of ℤ _), augL_of]
  refine ⟨fun w _ hw => ?_, fun v _ => ?_⟩
  · obtain ⟨m, rfl⟩ := unit_eq_zpow w
    rw [hpow] at hw
    have h1 := congrArg (fun v : Unit →₀ MonoidAlgebra ℤ
      (PresentedGroup ({FreeGroup.of ()} : Set (FreeGroup Unit))) => augL ℤ _ (v ())) hw
    simp only [Finsupp.smul_apply, Finsupp.single_eq_same, map_zsmul, haug, smul_eq_mul, mul_one,
      Finsupp.zero_apply, map_zero] at h1
    rw [h1, zpow_zero]
    exact one_mem _
  · have hc : ∀ c : MonoidAlgebra ℤ (PresentedGroup ({FreeGroup.of ()} : Set (FreeGroup Unit))),
        c = augL ℤ _ c • (1 : MonoidAlgebra ℤ _) := by
      intro c
      induction c using MonoidAlgebra.induction_on with
      | of g => rw [hG g, augL_of, one_smul, map_one]
      | add x y hx hy => rw [map_add, add_smul, ← hx, ← hy]
      | smul a x hx => rw [map_smul, smul_eq_mul, mul_smul, ← hx]
    refine ⟨FreeGroup.of () ^ (augL ℤ _ (v ())),
      Subgroup.zpow_mem _ (Subgroup.subset_normalClosure (Set.mem_singleton _)) _, ?_⟩
    rw [hpow]
    ext : 1
    rw [Finsupp.smul_apply, Finsupp.single_eq_same, ← hc]

/-- (C2) holds for a presentation without relators and without generators. -/
theorem c2_instance_empty : RelationModuleSequenceAt (∅ : Set (FreeGroup PEmpty.{u + 1})) := by
  intro D _ _
  refine ⟨fun w _ _ => ?_, fun v _ => ⟨1, one_mem _, Subsingleton.elim _ _⟩⟩
  rw [Subsingleton.elim w 1]
  exact one_mem _

/-! ### (C3) Lyndon's identity theorem -/

/-- Converse of (C3), valid for every `(r, n)`: the map `gC ↦ g·σ` is well defined. -/
theorem lyndon_converse {X : Type u} (r : FreeGroup X) (n : ℕ) (L : List (FreeGroup X × ℤ))
    (h : cosetSum ℤ r n L = 0) : conjProd r n L ∈ ⁅relKer (r ^ n), relKer (r ^ n)⁆ := by
  -- membership in `[R, R]` is detected in the abelianization of `R`
  have hab : ∀ x : relKer (r ^ n),
      Abelianization.of x = 1 ↔ (x : FreeGroup X) ∈ ⁅relKer (r ^ n), relKer (r ^ n)⁆ := by
    intro x
    rw [← MonoidHom.mem_ker, Abelianization.ker_of,
      ← Subgroup.map_subtype_commutator (relKer (r ^ n))]
    constructor
    · intro hx
      exact ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      rwa [← Subtype.ext hyx]
  -- the class of `u rⁿ u⁻¹` in `R_ab`, written additively
  let e : FreeGroup X → Additive (Abelianization (relKer (r ^ n))) := fun u =>
    Additive.ofMul (Abelianization.of ⟨u * r ^ n * u⁻¹, conj_mem_relKer r n u⟩)
  -- it only depends on the coset of `ū` modulo `C`
  have he : ∀ u u' : FreeGroup X,
      (QuotientGroup.mk (s := rootSubgroup r n) (oneRelMk (r ^ n) u)) =
        QuotientGroup.mk (oneRelMk (r ^ n) u') → e u = e u' := by
    intro u u' huu
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp (QuotientGroup.eq.mp huu)
    obtain ⟨v, hv⟩ : ∃ v, v = u * r ^ j := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w, w = v⁻¹ * u' := ⟨_, rfl⟩
    have hwR : w ∈ relKer (r ^ n) := by
      rw [← oneRelMk_eq_one_iff, hw, hv, map_mul, map_inv, map_mul, map_zpow, hj]
      group
    have hu' : u' = v * w := by
      rw [hw]
      group
    have hv' : u * r ^ n * u⁻¹ = v * r ^ n * v⁻¹ := by
      rw [hv]
      group
    have hmem : v * ⁅(r ^ n)⁻¹, w⁆ * v⁻¹ ∈ ⁅relKer (r ^ n), relKer (r ^ n)⁆ :=
      Subgroup.Normal.conj_mem inferInstance _
        (Subgroup.commutator_mem_commutator
          (inv_mem (Subgroup.subset_normalClosure (Set.mem_singleton _))) hwR) v
    change Additive.ofMul _ = Additive.ofMul _
    congr 1
    rw [← inv_mul_eq_one, ← map_inv, ← map_mul, hab]
    convert hmem using 1
    change (u * r ^ n * u⁻¹)⁻¹ * (u' * r ^ n * u'⁻¹) = _
    rw [hv', hu', commutatorElement_def]
    group
  have hsurj : Function.Surjective (fun u : FreeGroup X =>
      (QuotientGroup.mk (s := rootSubgroup r n) (oneRelMk (r ^ n) u))) := by
    intro c
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
    obtain ⟨u, rfl⟩ := oneRelMk_surjective (r ^ n) g
    exact ⟨u, rfl⟩
  -- the homomorphism `ℤ[G/C] → R_ab`, `[ū C] ↦ class of u rⁿ u⁻¹`
  let θ : ((OneRel (r ^ n) ⧸ rootSubgroup r n) →₀ ℤ) →+
      Additive (Abelianization (relKer (r ^ n))) :=
    Finsupp.liftAddHom fun c =>
      zmultiplesHom (Additive (Abelianization (relKer (r ^ n)))) (e (Function.surjInv hsurj c))
  have hθ : ∀ L : List (FreeGroup X × ℤ),
      (Additive.ofMul (Abelianization.of
        (⟨conjProd r n L, conjProd_mem_relKer r n L⟩ : relKer (r ^ n))) :
          Additive (Abelianization (relKer (r ^ n)))) = θ (cosetSum ℤ r n L) := by
    intro L
    induction L with
    | nil =>
      rw [cosetSum_nil, map_zero]
      exact congrArg Additive.ofMul (map_one Abelianization.of)
    | cons p L ih =>
      have hsplit : (⟨conjProd r n (p :: L), conjProd_mem_relKer r n (p :: L)⟩ :
          relKer (r ^ n)) =
          ⟨p.1 * r ^ n * p.1⁻¹, conj_mem_relKer r n p.1⟩ ^ p.2 *
            ⟨conjProd r n L, conjProd_mem_relKer r n L⟩ := by
        apply Subtype.ext
        simp
      rw [hsplit, map_mul, map_zpow, ofMul_mul, ofMul_zpow, ih, cosetSum_cons, map_add,
        Int.cast_id]
      congr 1
      change p.2 • e p.1 = _
      rw [Finsupp.liftAddHom_apply_single, zmultiplesHom_apply]
      congr 1
      exact he _ _ (Function.surjInv_eq hsurj _).symm
  have hfin := hθ L
  rw [h, map_zero] at hfin
  exact (hab _).mp (ofMul_eq_zero.mp hfin)

/-- (C3) holds for `⟨a | aⁿ⟩`: there `G/C` is a point, `R = ⟨aⁿ⟩` is abelian and the
statement says that `(aⁿ)^m = 1` only for `m = 0`. -/
theorem lyndon_cyclic_instance (n : ℕ) (hn : 1 ≤ n) :
    LyndonIdentityAt (FreeGroup.of () : FreeGroup Unit) n := by
  intro L hL
  have hbot : ⁅relKer ((FreeGroup.of () : FreeGroup Unit) ^ n), relKer (FreeGroup.of () ^ n)⁆ =
      ⊥ := by
    rw [eq_bot_iff, Subgroup.commutator_le]
    intro a _ b _
    rw [Subgroup.mem_bot, commutatorElement_def, unit_comm a b, mul_inv_cancel_right,
      mul_inv_cancel]
  rw [hbot, Subgroup.mem_bot] at hL
  have hprod : ∀ L : List (FreeGroup Unit × ℤ),
      (L.map fun p => (p.1 * FreeGroup.of () ^ n * p.1⁻¹) ^ p.2).prod =
        (FreeGroup.of () : FreeGroup Unit) ^ ((n : ℤ) * (L.map Prod.snd).sum) := by
    intro L
    induction L with
    | nil => simp
    | cons p L ih =>
      rw [List.map_cons, List.prod_cons, ih, unit_comm p.1, mul_inv_cancel_right, List.map_cons,
        List.sum_cons, mul_add, zpow_add, zpow_mul _ (n : ℤ) p.2, zpow_natCast]
  have hsub : ∀ c : OneRel ((FreeGroup.of () : FreeGroup Unit) ^ n) ⧸
      rootSubgroup (FreeGroup.of ()) n, c = QuotientGroup.mk 1 := by
    intro c
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
    obtain ⟨w, rfl⟩ := oneRelMk_surjective _ g
    obtain ⟨m, rfl⟩ := unit_eq_zpow w
    rw [QuotientGroup.eq, mul_one, inv_mem_iff, map_zpow]
    exact Subgroup.zpow_mem_zpowers _ m
  have hsum : ∀ L : List (FreeGroup Unit × ℤ),
      (L.map fun p =>
        Finsupp.single
          (QuotientGroup.mk (s := rootSubgroup (FreeGroup.of () : FreeGroup Unit) n)
            (PresentedGroup.mk ({FreeGroup.of () ^ n} : Set (FreeGroup Unit)) p.1))
          p.2).sum =
        Finsupp.single (QuotientGroup.mk 1) (L.map Prod.snd).sum := by
    intro L
    induction L with
    | nil => simp
    | cons p L ih =>
      rw [List.map_cons, List.sum_cons, ih, hsub (QuotientGroup.mk _), List.map_cons,
        List.sum_cons, Finsupp.single_add]
  rw [hprod] at hL
  have hk : (n : ℤ) * (L.map Prod.snd).sum = 0 := by
    have h1 : FreeGroup.lift (fun _ : Unit => Multiplicative.ofAdd (1 : ℤ))
        ((FreeGroup.of () : FreeGroup Unit) ^ ((n : ℤ) * (L.map Prod.snd).sum)) = 1 := by
      rw [hL, map_one]
    rw [map_zpow, FreeGroup.lift_apply_of, ← ofAdd_zsmul, ofAdd_eq_one, smul_eq_mul,
      mul_one] at h1
    exact h1
  have hs : (L.map Prod.snd).sum = 0 := by
    rcases mul_eq_zero.mp hk with h | h
    · omega
    · exact h
  rw [hsum, hs, Finsupp.single_zero]

/-- Without the hypothesis "not a proper power" the conclusion of (C3) fails: for `r = a²`,
`n = 1` we have `C = ⟨ā²⟩ = 1` but `a·r·a⁻¹ = r`. -/
theorem lyndon_fails_for_proper_power :
    ¬ LyndonIdentityAt ((FreeGroup.of () : FreeGroup Unit) ^ 2) 1 := by
  intro h
  have h1 := h [(FreeGroup.of (), 1), (1, -1)] (by
    have hp : ([(FreeGroup.of (), (1 : ℤ)), (1, -1)].map fun p : FreeGroup Unit × ℤ =>
        (p.1 * ((FreeGroup.of () : FreeGroup Unit) ^ 2) ^ 1 * p.1⁻¹) ^ p.2).prod = 1 := by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      group
    rw [hp]
    exact one_mem _)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h1
  -- the two cosets `[ā]` and `[1]` coincide
  have hcos : (QuotientGroup.mk (s := rootSubgroup ((FreeGroup.of () : FreeGroup Unit) ^ 2) 1)
      (PresentedGroup.mk {((FreeGroup.of () : FreeGroup Unit) ^ 2) ^ 1} 1)) =
      QuotientGroup.mk (PresentedGroup.mk {((FreeGroup.of () : FreeGroup Unit) ^ 2) ^ 1}
        (FreeGroup.of ())) := by
    by_contra hne
    have h2 := DFunLike.congr_fun h1
      (QuotientGroup.mk (PresentedGroup.mk {((FreeGroup.of () : FreeGroup Unit) ^ 2) ^ 1}
        (FreeGroup.of ())))
    rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne' hne] at h2
    simp at h2
  -- `C = ⟨ā²⟩` is trivial, so `ā = 1` in `⟨a | a²⟩`
  have hroot : PresentedGroup.mk {((FreeGroup.of () : FreeGroup Unit) ^ 2) ^ 1}
      ((FreeGroup.of () : FreeGroup Unit) ^ 2) = 1 :=
    PresentedGroup.one_of_mem (by simp)
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp (QuotientGroup.eq.mp hcos)
  rw [hroot, one_zpow, map_one, inv_one, one_mul] at hj
  -- but `a ↦ 1 ∈ ℤ/2` kills the relator and not `a`
  let φ : PresentedGroup {((FreeGroup.of () : FreeGroup Unit) ^ 2) ^ 1} →*
      Multiplicative (ZMod 2) :=
    PresentedGroup.toGroup (f := fun _ => Multiplicative.ofAdd (1 : ZMod 2)) (by
      intro s hs
      rw [Set.mem_singleton_iff] at hs
      subst hs
      rw [pow_one, map_pow, FreeGroup.lift_apply_of]
      rfl)
  have h3 := congrArg φ hj
  rw [map_one] at h3
  have h4 : φ (PresentedGroup.mk _ (FreeGroup.of ())) = Multiplicative.ofAdd (1 : ZMod 2) :=
    PresentedGroup.toGroup.of _
  rw [h4] at h3
  exact absurd h3.symm (by decide)

end Sanity

end Moldavanskii1163
