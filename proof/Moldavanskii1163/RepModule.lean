import Moldavanskii1163.Hypotheses

/-!
# Modules over a group algebra coming from linear actions

Generic plumbing, independent of one-relator groups.  A `k`-module `V` with a `k`-linear action
`ρ : Representation k H V` of a group `H` is turned into a `k[H]`-module `RepMod ρ` (a type
synonym of `V`; the same construction as mathlib's `Representation.asModule`, restated here for
`AddCommGroup`s so that instance resolution is syntactic).  We add:

* `repModHom`: an `H`-equivariant `k`-linear map is `k[H]`-linear;
* `smulRep`: restriction of a `k[K]`-module along a group homomorphism `H → K`;
* `permRep`: the permutation representation on `S →₀ k` of an action `H → Perm S`;
* `free_repMod_of_permutes_basis`: if `H` permutes a `k`-basis of `V` freely, then `V` is a
  free `k[H]`-module;
* the trivial module `k` and the augmentation ideal as a kernel.

Everything in this file is proved.
-/

namespace Moldavanskii1163

open MonoidAlgebra

variable {k : Type*} [CommRing k] {H : Type*} [Group H]

section RepMod

variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- `V` regarded as a `k[H]`-module through the representation `ρ`. -/
@[nolint unusedArguments]
def RepMod (_ρ : Representation k H V) : Type _ := V

instance (ρ : Representation k H V) : AddCommGroup (RepMod ρ) :=
  inferInstanceAs (AddCommGroup V)

noncomputable instance (ρ : Representation k H V) : Module (MonoidAlgebra k H) (RepMod ρ) :=
  Module.compHom V (ρ.asAlgebraHom : MonoidAlgebra k H →+* Module.End k V)

/-- The identity map `RepMod ρ → V`. -/
def RepMod.val {ρ : Representation k H V} (v : RepMod ρ) : V := v

/-- The identity map `V → RepMod ρ`. -/
def RepMod.mk (ρ : Representation k H V) (v : V) : RepMod ρ := v

theorem RepMod.smul_def (ρ : Representation k H V) (a : MonoidAlgebra k H) (v : RepMod ρ) :
    a • v = RepMod.mk ρ (ρ.asAlgebraHom a v.val) :=
  rfl

theorem RepMod.of_smul (ρ : Representation k H V) (h : H) (v : RepMod ρ) :
    MonoidAlgebra.of k H h • v = RepMod.mk ρ (ρ h v.val) := by
  rw [RepMod.smul_def, Representation.asAlgebraHom_of]

/-- An equivariant linear map commutes with the action of the whole group algebra. -/
theorem asAlgebraHom_comm (ρ : Representation k H V) (σ : Representation k H W)
    (f : V →ₗ[k] W) (hf : ∀ h v, f (ρ h v) = σ h (f v)) (a : MonoidAlgebra k H) (v : V) :
    f (ρ.asAlgebraHom a v) = σ.asAlgebraHom a (f v) := by
  induction a using MonoidAlgebra.induction_on generalizing v with
  | of g => simp only [Representation.asAlgebraHom_of, hf]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | smul c x hx => simp only [map_smul, LinearMap.smul_apply, hx]

/-- An `H`-equivariant `k`-linear map, as a `k[H]`-linear map between the associated modules. -/
noncomputable def repModHom (ρ : Representation k H V) (σ : Representation k H W)
    (f : V →ₗ[k] W) (hf : ∀ h v, f (ρ h v) = σ h (f v)) :
    RepMod ρ →ₗ[MonoidAlgebra k H] RepMod σ where
  toFun v := RepMod.mk σ (f v.val)
  map_add' x y := map_add f x.val y.val
  map_smul' a v := asAlgebraHom_comm ρ σ f hf a v.val

@[simp]
theorem repModHom_apply (ρ : Representation k H V) (σ : Representation k H W)
    (f : V →ₗ[k] W) (hf : ∀ h v, f (ρ h v) = σ h (f v)) (v : RepMod ρ) :
    (repModHom ρ σ f hf v).val = f v.val :=
  rfl

end RepMod

section SmulRep

variable (k)
variable {K : Type*} [Group K]

/-- Restriction along a group homomorphism `j : H → K` of a `k[K]`-module `M`, as a
representation of `H`: `h` acts as multiplication by the group element `j h`. -/
noncomputable def smulRep (j : H →* K) (M : Type*) [AddCommGroup M] [Module k M]
    [Module (MonoidAlgebra k K) M] [SMulCommClass (MonoidAlgebra k K) k M] :
    Representation k H M :=
  (DistribMulAction.toModuleEnd k M).comp ((MonoidAlgebra.of k K).comp j)

@[simp]
theorem smulRep_apply (j : H →* K) (M : Type*) [AddCommGroup M] [Module k M]
    [Module (MonoidAlgebra k K) M] [SMulCommClass (MonoidAlgebra k K) k M] (h : H) (v : M) :
    smulRep k j M h v = MonoidAlgebra.of k K (j h) • v :=
  rfl

/-- The permutation representation of an action `a : H → Perm S` on `S →₀ k`. -/
noncomputable def permRep {S : Type*} (a : H →* Equiv.Perm S) : Representation k H (S →₀ k) where
  toFun h := Finsupp.lmapDomain k k (a h)
  map_one' := by
    ext s
    simp
  map_mul' x y := by
    ext s
    simp

@[simp]
theorem permRep_single {S : Type*} (a : H →* Equiv.Perm S) (h : H) (s : S) (c : k) :
    permRep k a h (Finsupp.single s c) = Finsupp.single (a h s) c := by
  simp [permRep]

end SmulRep

section Free

variable {V : Type*} [AddCommGroup V] [Module k V]

/-- The orbit relation of an action given as a homomorphism into a permutation group. -/
private def orbSetoid {S : Type*} (a : H →* Equiv.Perm S) : Setoid S where
  r s t := ∃ h, a h s = t
  iseqv :=
    { refl := fun s => ⟨1, by simp⟩
      symm := by
        rintro s t ⟨h, rfl⟩
        exact ⟨h⁻¹, by simp⟩
      trans := by
        rintro s t u ⟨h, rfl⟩ ⟨g, rfl⟩
        exact ⟨g * h, by simp⟩ }

/-- For a free action, a choice of orbit representatives gives a bijection between
`(orbits) × H` and the set acted upon: `(ω, h) ↦ h • (representative of ω)`. -/
private noncomputable def orbEquiv {S : Type*} (a : H →* Equiv.Perm S)
    (hfree : ∀ h s, a h s = s → h = 1) : (Σ _ : Quotient (orbSetoid a), H) ≃ S :=
  Equiv.ofBijective (fun p => a p.2 (Quotient.out p.1)) (by
    constructor
    · rintro ⟨ω, h⟩ ⟨ω', h'⟩ hp
      replace hp : a h (Quotient.out ω) = a h' (Quotient.out ω') := hp
      have hmul : a (h'⁻¹ * h) (Quotient.out ω) = Quotient.out ω' := by
        rw [map_mul, Equiv.Perm.mul_apply, hp, ← Equiv.Perm.mul_apply, ← map_mul,
          inv_mul_cancel, map_one, Equiv.Perm.one_apply]
      have hω : ω = ω' := by
        rw [← Quotient.out_eq ω, ← Quotient.out_eq ω']
        exact Quotient.sound ⟨h'⁻¹ * h, hmul⟩
      subst hω
      have h1 : h'⁻¹ * h = 1 := hfree _ _ hmul
      rw [inv_mul_eq_one] at h1
      rw [h1]
    · intro s
      obtain ⟨h, hh⟩ : (orbSetoid a).r (Quotient.out (Quotient.mk (orbSetoid a) s)) s :=
        Quotient.exact (Quotient.out_eq _)
      exact ⟨⟨_, h⟩, hh⟩)

private theorem orbEquiv_apply {S : Type*} (a : H →* Equiv.Perm S)
    (hfree : ∀ h s, a h s = s → h = 1) (ω : Quotient (orbSetoid a)) (h : H) :
    orbEquiv a hfree ⟨ω, h⟩ = a h (Quotient.out ω) :=
  rfl

/-- **Free actions give free modules.**  If `H` permutes a `k`-basis of `V` and the action on
the index set is free, then `V` is a free `k[H]`-module (a basis is given by the basis vectors
indexed by a set of orbit representatives). -/
theorem free_repMod_of_permutes_basis {S : Type*} (ρ : Representation k H V)
    (b : Module.Basis S k V) (a : H →* Equiv.Perm S)
    (hb : ∀ h s, ρ h (b s) = b (a h s)) (hfree : ∀ h s, a h s = s → h = 1) :
    Module.Free (MonoidAlgebra k H) (RepMod ρ) := by
  classical
  -- `k`-basis of `⊕_Ω k[H]` indexed by `Ω × H`, and the `k`-linear equivalence with `V` matching
  -- it with the basis `b` along `orbEquiv`.
  let B₁ : Module.Basis (Σ _ : Quotient (orbSetoid a), H) k
      (Quotient (orbSetoid a) →₀ MonoidAlgebra k H) :=
    Finsupp.basis fun _ => MonoidAlgebra.basis H k
  let E : (Quotient (orbSetoid a) →₀ MonoidAlgebra k H) ≃ₗ[k] V :=
    B₁.equiv b (orbEquiv a hfree)
  -- the `k[H]`-linear map sending the `ω`-th generator to the basis vector of the representative
  let f : (Quotient (orbSetoid a) →₀ MonoidAlgebra k H) →ₗ[MonoidAlgebra k H] RepMod ρ :=
    Finsupp.linearCombination (MonoidAlgebra k H) fun ω => RepMod.mk ρ (b (Quotient.out ω))
  have hfE : ∀ x, (f x).val = E x := by
    intro x
    induction x using Finsupp.induction_linear with
    | zero =>
      rw [map_zero, map_zero]
      rfl
    | add x y hx hy =>
      rw [map_add, map_add, ← hx, ← hy]
      rfl
    | single ω m =>
      induction m using MonoidAlgebra.induction_linear with
      | zero =>
        rw [Finsupp.single_zero, map_zero, map_zero]
        rfl
      | add m m' hm hm' =>
        rw [Finsupp.single_add, map_add, map_add, ← hm, ← hm']
        rfl
      | single h c =>
        have h1 : Finsupp.single ω (MonoidAlgebra.single h c) = c • B₁ ⟨ω, h⟩ := by
          simp only [B₁, Finsupp.coe_basis, MonoidAlgebra.basis_apply, Finsupp.smul_single,
            MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        have h2 : E (Finsupp.single ω (MonoidAlgebra.single h c)) =
            c • b (a h (Quotient.out ω)) := by
          rw [h1, map_smul, Module.Basis.equiv_apply, orbEquiv_apply]
        rw [h2, Finsupp.linearCombination_single, RepMod.smul_def,
          Representation.asAlgebraHom_single]
        show c • ρ h (b (Quotient.out ω)) = _
        rw [hb]
  have hbij : Function.Bijective f := by
    constructor
    · intro x y hxy
      apply E.injective
      rw [← hfE, ← hfE, hxy]
    · intro v
      obtain ⟨x, hx⟩ := E.surjective v.val
      exact ⟨x, (hfE x).trans hx⟩
  exact Module.Free.of_equiv (LinearEquiv.ofBijective f hbij)

variable (k)
variable {K : Type*} [Group K]

/-- For an injective homomorphism `j : H → K`, the group algebra `k[K]` is a free
`k[H]`-module. -/
theorem free_smulRep_monoidAlgebra (j : H →* K) (hj : Function.Injective j) :
    Module.Free (MonoidAlgebra k H) (RepMod (smulRep k j (MonoidAlgebra k K))) := by
  refine free_repMod_of_permutes_basis (smulRep k j (MonoidAlgebra k K))
    (MonoidAlgebra.basis K k) ((MulAction.toPermHom K K).comp j) ?_ ?_
  · intro h g
    rw [smulRep_apply, MonoidAlgebra.basis_apply, MonoidAlgebra.basis_apply, smul_eq_mul,
      MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, one_mul]
    rfl
  · intro h g hg
    replace hg : j h * g = g := hg
    exact hj (by rw [map_one]; exact mul_eq_right.mp hg)

/-- For an injective homomorphism `j : H → K`, `⊕_{x ∈ X} k[K]·e_x` is a free `k[H]`-module. -/
theorem free_smulRep_finsupp (j : H →* K) (hj : Function.Injective j) (X : Type*) :
    Module.Free (MonoidAlgebra k H) (RepMod (smulRep k j (X →₀ MonoidAlgebra k K))) := by
  let a : H →* Equiv.Perm (Σ _ : X, K) :=
    { toFun := fun h => Equiv.sigmaCongrRight fun _ => Equiv.mulLeft (j h)
      map_one' := by
        ext ⟨x, g⟩ <;> simp
      map_mul' := fun h h' => by
        ext ⟨x, g⟩ <;> simp }
  have ha : ∀ h x g, a h ⟨x, g⟩ = ⟨x, j h * g⟩ := fun _ _ _ => rfl
  refine free_repMod_of_permutes_basis (smulRep k j (X →₀ MonoidAlgebra k K))
    (Finsupp.basis fun _ : X => MonoidAlgebra.basis K k) a ?_ ?_
  · rintro h ⟨x, g⟩
    rw [ha, smulRep_apply, Finsupp.coe_basis]
    simp only [MonoidAlgebra.basis_apply]
    rw [Finsupp.smul_single, smul_eq_mul, MonoidAlgebra.of_apply,
      MonoidAlgebra.single_mul_single, one_mul]
  · rintro h ⟨x, g⟩ hg
    rw [ha] at hg
    have hg' : j h * g = g := by
      simpa using hg
    exact hj (by rw [map_one]; exact mul_eq_right.mp hg')

end Free

section Trivial

variable (k)

/-- The augmentation `k[G] → k`, `g ↦ 1`, as a `k`-linear map. -/
noncomputable def augL (G : Type*) [Group G] : MonoidAlgebra k G →ₗ[k] k :=
  (MonoidAlgebra.lift k k G (1 : G →* k)).toLinearMap

@[simp]
theorem augL_of (G : Type*) [Group G] (g : G) : augL k G (MonoidAlgebra.of k G g) = 1 := by
  simp [augL]

theorem augL_single (G : Type*) [Group G] (g : G) (c : k) :
    augL k G (MonoidAlgebra.single g c) = c := by
  simp [augL]

theorem augL_mul (G : Type*) [Group G] (a b : MonoidAlgebra k G) :
    augL k G (a * b) = augL k G a * augL k G b := by
  simp [augL]

theorem augL_surjective (G : Type*) [Group G] : Function.Surjective (augL k G) := fun c =>
  ⟨MonoidAlgebra.single 1 c, augL_single k G 1 c⟩

theorem mem_augIdeal_iff (G : Type*) [Group G] (a : MonoidAlgebra k G) :
    a ∈ augIdeal k G ↔ augL k G a = 0 :=
  Iff.rfl

/-- The trivial `k[H]`-module `k`. -/
abbrev TrivMod (k : Type*) [CommRing k] (H : Type*) [Group H] : Type _ :=
  RepMod (Representation.trivial k H k)

/-- The augmentation as a `k[H]`-linear map `k[H] → k` onto the trivial module. -/
noncomputable def augMod (H : Type*) [Group H] :
    MonoidAlgebra k H →ₗ[MonoidAlgebra k H] TrivMod k H :=
  LinearMap.toSpanSingleton (MonoidAlgebra k H) (TrivMod k H)
    (RepMod.mk (Representation.trivial k H k) 1)

theorem augMod_apply (H : Type*) [Group H] (a : MonoidAlgebra k H) :
    (augMod k H a).val = augL k H a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero =>
    rw [map_zero, map_zero]
    rfl
  | add x y hx hy =>
    rw [map_add, map_add, ← hx, ← hy]
    rfl
  | single h c =>
    rw [augL_single, augMod, LinearMap.toSpanSingleton_apply, RepMod.smul_def,
      Representation.asAlgebraHom_single]
    show c • Representation.trivial k H k h (1 : k) = c
    rw [Representation.trivial_apply, smul_eq_mul, mul_one]

theorem augMod_surjective (H : Type*) [Group H] : Function.Surjective (augMod k H) := by
  intro c
  refine ⟨MonoidAlgebra.single 1 c.val, ?_⟩
  have h := augMod_apply k H (MonoidAlgebra.single 1 c.val)
  rw [augL_single] at h
  exact h

theorem ker_augMod (H : Type*) [Group H] : LinearMap.ker (augMod k H) = augIdeal k H := by
  ext a
  rw [LinearMap.mem_ker, mem_augIdeal_iff, ← augMod_apply]
  exact Iff.rfl

end Trivial

end Moldavanskii1163
