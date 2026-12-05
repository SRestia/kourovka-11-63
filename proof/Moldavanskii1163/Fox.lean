import Mathlib

/-!
# Fox derivatives

For a group homomorphism `q : F(X) → G` and a commutative ring `k` we define the crossed
homomorphism

  `foxD k q : F(X) → ⊕_{x ∈ X} k[G]·e_x`,  `foxD k q w = ∑ₓ q(∂w/∂x) · e_x`,

characterised by `foxD (of x) = e_x` and `foxD (u v) = foxD u + q(u) • foxD v`
(`foxD_of`, `foxD_mul`, `foxD_unique`), and the boundary map
`d1 k q : ⊕ k[G]·e_x → k[G]`, `e_x ↦ q(x) − 1`.

The definition goes through the semidirect product `(⊕ k[G]·e_x) ⋊ G`.  The two defining laws
are proved here, so that the object fed to hypothesis (C2) is known to satisfy its premises;
all further lemmas of this file are proved as well.
-/

namespace Moldavanskii1163

open MonoidAlgebra

universe u

variable {X : Type u} (k : Type*) [CommRing k] {G : Type*} [Group G]

/-- The action of `G` on `⊕ k[G]·e_x` (written multiplicatively) by left multiplication, as a
homomorphism into the automorphism group; used only to form the semidirect product. -/
noncomputable def foxAct (X : Type u) (G : Type*) [Group G] :
    G →* MulAut (Multiplicative (X →₀ MonoidAlgebra k G)) where
  toFun g :=
    { toFun := fun m => Multiplicative.ofAdd (MonoidAlgebra.of k G g • Multiplicative.toAdd m)
      invFun := fun m =>
        Multiplicative.ofAdd (MonoidAlgebra.of k G g⁻¹ • Multiplicative.toAdd m)
      left_inv := fun m => by
        show Multiplicative.ofAdd
          (MonoidAlgebra.of k G g⁻¹ • (MonoidAlgebra.of k G g • Multiplicative.toAdd m)) = m
        rw [smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
        rfl
      right_inv := fun m => by
        show Multiplicative.ofAdd
          (MonoidAlgebra.of k G g • (MonoidAlgebra.of k G g⁻¹ • Multiplicative.toAdd m)) = m
        rw [smul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
        rfl
      map_mul' := fun a b => by
        show Multiplicative.ofAdd
            (MonoidAlgebra.of k G g • (Multiplicative.toAdd a + Multiplicative.toAdd b)) =
          Multiplicative.ofAdd (MonoidAlgebra.of k G g • Multiplicative.toAdd a +
            MonoidAlgebra.of k G g • Multiplicative.toAdd b)
        rw [smul_add] }
  map_one' := by
    refine MulEquiv.ext fun m => ?_
    show Multiplicative.ofAdd (MonoidAlgebra.of k G 1 • Multiplicative.toAdd m) = m
    rw [map_one, one_smul]
    rfl
  map_mul' g h := by
    refine MulEquiv.ext fun m => ?_
    show Multiplicative.ofAdd (MonoidAlgebra.of k G (g * h) • Multiplicative.toAdd m) =
      Multiplicative.ofAdd
        (MonoidAlgebra.of k G g • (MonoidAlgebra.of k G h • Multiplicative.toAdd m))
    rw [map_mul, mul_smul]

/-- The homomorphism `F(X) → (⊕ k[G]·e_x) ⋊ G`, `x ↦ (e_x, q x)`. -/
noncomputable def foxHom (q : FreeGroup X →* G) :
    FreeGroup X →* Multiplicative (X →₀ MonoidAlgebra k G) ⋊[foxAct k X G] G :=
  FreeGroup.lift fun x =>
    ⟨Multiplicative.ofAdd (Finsupp.single x (1 : MonoidAlgebra k G)), q (FreeGroup.of x)⟩

/-- The Fox derivative vector of `w`, with coefficients pushed to `k[G]` along `q`. -/
noncomputable def foxD (q : FreeGroup X →* G) (w : FreeGroup X) : X →₀ MonoidAlgebra k G :=
  Multiplicative.toAdd (foxHom k q w).left

/-- The boundary map `∂₁ : ⊕ k[G]·e_x → k[G]`, `e_x ↦ q(x) − 1`. -/
noncomputable def d1 (q : FreeGroup X →* G) :
    (X →₀ MonoidAlgebra k G) →ₗ[MonoidAlgebra k G] MonoidAlgebra k G :=
  Finsupp.linearCombination (MonoidAlgebra k G)
    fun x => MonoidAlgebra.of k G (q (FreeGroup.of x)) - 1

variable {k}

theorem foxHom_right (q : FreeGroup X →* G) (w : FreeGroup X) : (foxHom k q w).right = q w := by
  have h : (SemidirectProduct.rightHom.comp (foxHom k q)) = q := by
    ext x
    simp [foxHom]
  exact DFunLike.congr_fun h w

@[simp]
theorem foxD_of (q : FreeGroup X →* G) (x : X) :
    foxD k q (FreeGroup.of x) = Finsupp.single x 1 := by
  simp [foxD, foxHom]

theorem foxD_mul (q : FreeGroup X →* G) (u v : FreeGroup X) :
    foxD k q (u * v) = foxD k q u + MonoidAlgebra.of k G (q u) • foxD k q v := by
  simp only [foxD, map_mul, SemidirectProduct.mul_left, foxHom_right]
  rfl

theorem d1_apply (q : FreeGroup X →* G) (v : X →₀ MonoidAlgebra k G) :
    d1 k q v = v.sum fun x a => a * (MonoidAlgebra.of k G (q (FreeGroup.of x)) - 1) := by
  simp [d1, Finsupp.linearCombination_apply]

@[simp]
theorem foxD_one (q : FreeGroup X →* G) : foxD k q 1 = 0 := by
  simp [foxD]

theorem foxD_inv (q : FreeGroup X →* G) (u : FreeGroup X) :
    foxD k q u⁻¹ = -(MonoidAlgebra.of k G (q u)⁻¹ • foxD k q u) := by
  have h := foxD_mul (k := k) q u⁻¹ u
  rw [inv_mul_cancel, foxD_one, map_inv] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- `∂(uⁿ)/∂x = (1 + u + ⋯ + uⁿ⁻¹) ∂u/∂x`. -/
theorem foxD_pow (q : FreeGroup X →* G) (u : FreeGroup X) (n : ℕ) :
    foxD k q (u ^ n) =
      (∑ i ∈ Finset.range n, MonoidAlgebra.of k G (q u) ^ i) • foxD k q u := by
  induction n with
  | zero => rw [pow_zero, foxD_one, Finset.range_zero, Finset.sum_empty, zero_smul]
  | succ m ih =>
    rw [pow_succ, foxD_mul, ih, Finset.sum_range_succ, add_smul, map_pow, map_pow]

/-- On `ker q` the Fox derivative is additive. -/
theorem foxD_mul_of_mem_ker (q : FreeGroup X →* G) {u : FreeGroup X} (hu : q u = 1)
    (v : FreeGroup X) : foxD k q (u * v) = foxD k q u + foxD k q v := by
  rw [foxD_mul, hu, map_one, one_smul]

theorem foxD_zpow_of_mem_ker (q : FreeGroup X →* G) {u : FreeGroup X} (hu : q u = 1) (m : ℤ) :
    foxD k q (u ^ m) = m • foxD k q u := by
  have hinv : foxD k q u⁻¹ = -foxD k q u := by
    rw [foxD_inv, hu, inv_one, map_one, one_smul]
  induction m with
  | zero => rw [zpow_zero, foxD_one, zero_smul]
  | succ i ih =>
    have hq : q (u ^ (i : ℤ)) = 1 := by rw [map_zpow, hu, one_zpow]
    rw [zpow_add_one, foxD_mul_of_mem_ker q hq, ih, add_smul, one_smul]
  | pred i ih =>
    have hq : q (u ^ (-(i : ℤ))) = 1 := by rw [map_zpow, hu, one_zpow]
    rw [zpow_sub_one, foxD_mul_of_mem_ker q hq, ih, hinv, sub_smul, one_smul, sub_eq_add_neg]

/-- Conjugation acts on the Fox derivative of an element of `ker q` by left multiplication. -/
theorem foxD_conj_of_mem_ker (q : FreeGroup X →* G) (u : FreeGroup X) {w : FreeGroup X}
    (hw : q w = 1) :
    foxD k q (u * w * u⁻¹) = MonoidAlgebra.of k G (q u) • foxD k q w := by
  rw [foxD_mul, foxD_mul, foxD_inv, map_mul, hw, mul_one, smul_neg, smul_smul, ← map_mul,
    mul_inv_cancel, map_one, one_smul]
  abel

/-- A crossed homomorphism is determined by its values on the generators. -/
theorem foxD_unique (q : FreeGroup X →* G) (D : FreeGroup X → (X →₀ MonoidAlgebra k G))
    (hof : ∀ x, D (FreeGroup.of x) = Finsupp.single x 1)
    (hmul : ∀ u v, D (u * v) = D u + MonoidAlgebra.of k G (q u) • D v) :
    D = foxD k q := by
  have h1 : D 1 = 0 := by
    have h := hmul 1 1
    rw [mul_one, map_one, map_one, one_smul] at h
    exact left_eq_add.mp h
  have hinv : ∀ u, D u⁻¹ = -(MonoidAlgebra.of k G (q u)⁻¹ • D u) := by
    intro u
    have h := hmul u⁻¹ u
    rw [inv_mul_cancel, h1, map_inv] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  funext w
  induction w using FreeGroup.induction_on with
  | C1 => rw [h1, foxD_one]
  | of x => rw [hof, foxD_of]
  | inv_of x ih => rw [hinv, foxD_inv, ih]
  | mul u v hu hv => rw [hmul, foxD_mul, hu, hv]

/-- **Fox's fundamental formula**, pushed to `k[G]`: `∑ₓ q(∂w/∂x)(q(x) − 1) = q(w) − 1`. -/
theorem d1_foxD (q : FreeGroup X →* G) (w : FreeGroup X) :
    d1 k q (foxD k q w) = MonoidAlgebra.of k G (q w) - 1 := by
  induction w using FreeGroup.induction_on with
  | C1 => rw [foxD_one, map_zero, map_one, map_one, sub_self]
  | of x =>
    rw [foxD_of, d1, Finsupp.linearCombination_single, one_smul]
  | inv_of x ih =>
    rw [foxD_inv, map_neg, map_smul, ih, smul_eq_mul, mul_sub, ← map_mul, inv_mul_cancel,
      map_one, mul_one, neg_sub, map_inv q]
  | mul u v hu hv =>
    rw [foxD_mul, map_add, map_smul, hu, hv, smul_eq_mul, map_mul, map_mul, mul_sub, mul_one]
    abel

/-- `∂₁` is also linear over the coefficient ring `k`. -/
theorem d1_smul_coeff (q : FreeGroup X →* G) (c : k) (v : X →₀ MonoidAlgebra k G) :
    d1 k q (c • v) = c • d1 k q v :=
  (d1 k q).map_smul_of_tower c v

/-- A ring homomorphism applied coefficientwise is semilinear. -/
theorem fox_mapRange_ringHom_smul {A B : Type*} [Ring A] [Ring B] (f : A →+* B) (c : A)
    (v : X →₀ A) :
    Finsupp.mapRange f (map_zero f) (c • v) = f c • Finsupp.mapRange f (map_zero f) v := by
  ext x
  simp only [Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul, map_mul]

theorem fox_mapDomainRingHom_of {G' : Type*} [Group G'] (π : G →* G') (g : G) :
    MonoidAlgebra.mapDomainRingHom k π (MonoidAlgebra.of k G g) = MonoidAlgebra.of k G' (π g) := by
  simp only [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomainRingHom_apply,
    MonoidAlgebra.mapDomain_single]

theorem fox_mapRingHom_of {k' : Type*} [CommRing k'] (f : k →+* k') (g : G) :
    MonoidAlgebra.mapRingHom G f (MonoidAlgebra.of k G g) = MonoidAlgebra.of k' G g := by
  simp only [MonoidAlgebra.of_apply, MonoidAlgebra.mapRingHom_single, map_one]

/-- Naturality in the target group. -/
theorem mapRange_foxD_mapDomain {G' : Type*} [Group G'] (q : FreeGroup X →* G) (π : G →* G')
    (w : FreeGroup X) :
    Finsupp.mapRange (MonoidAlgebra.mapDomainRingHom k π) (map_zero _) (foxD k q w) =
      foxD k (π.comp q) w := by
  refine congrFun (foxD_unique (π.comp q)
    (fun w => Finsupp.mapRange (MonoidAlgebra.mapDomainRingHom k π) (map_zero _) (foxD k q w))
    (fun x => ?_) (fun u v => ?_)) w
  · rw [foxD_of, Finsupp.mapRange_single, map_one]
  · rw [foxD_mul, Finsupp.mapRange_add (map_add _), fox_mapRange_ringHom_smul, fox_mapDomainRingHom_of,
      MonoidHom.comp_apply]

/-- Naturality in the coefficient ring. -/
theorem mapRange_foxD_mapRingHom {k' : Type*} [CommRing k'] (f : k →+* k')
    (q : FreeGroup X →* G) (w : FreeGroup X) :
    Finsupp.mapRange (MonoidAlgebra.mapRingHom G f) (map_zero _) (foxD k q w) =
      foxD k' q w := by
  refine congrFun (foxD_unique q
    (fun w => Finsupp.mapRange (MonoidAlgebra.mapRingHom G f) (map_zero _) (foxD k q w))
    (fun x => ?_) (fun u v => ?_)) w
  · rw [foxD_of, Finsupp.mapRange_single, map_one]
  · rw [foxD_mul, Finsupp.mapRange_add (map_add _), fox_mapRange_ringHom_smul, fox_mapRingHom_of]

/-- `∂₁` commutes with pushing forward along a group homomorphism. -/
theorem d1_mapRange_mapDomain {G' : Type*} [Group G'] (q : FreeGroup X →* G) (π : G →* G')
    (v : X →₀ MonoidAlgebra k G) :
    d1 k (π.comp q) (Finsupp.mapRange (MonoidAlgebra.mapDomainRingHom k π) (map_zero _) v) =
      MonoidAlgebra.mapDomainRingHom k π (d1 k q v) := by
  induction v using Finsupp.induction_linear with
  | zero => rw [Finsupp.mapRange_zero, map_zero, map_zero, map_zero]
  | add v w hv hw => rw [Finsupp.mapRange_add (map_add _), map_add, map_add, map_add, hv, hw]
  | single x a =>
    rw [Finsupp.mapRange_single, d1, d1, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, smul_eq_mul, smul_eq_mul, map_mul, map_sub, map_one,
      fox_mapDomainRingHom_of, MonoidHom.comp_apply]

/-- `∂₁` commutes with change of coefficients. -/
theorem d1_mapRange_mapRingHom {k' : Type*} [CommRing k'] (f : k →+* k')
    (q : FreeGroup X →* G) (v : X →₀ MonoidAlgebra k G) :
    d1 k' q (Finsupp.mapRange (MonoidAlgebra.mapRingHom G f) (map_zero _) v) =
      MonoidAlgebra.mapRingHom G f (d1 k q v) := by
  induction v using Finsupp.induction_linear with
  | zero => rw [Finsupp.mapRange_zero, map_zero, map_zero, map_zero]
  | add v w hv hw => rw [Finsupp.mapRange_add (map_add _), map_add, map_add, map_add, hv, hw]
  | single x a =>
    rw [Finsupp.mapRange_single, d1, d1, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, smul_eq_mul, smul_eq_mul, map_mul, map_sub, map_one,
      fox_mapRingHom_of]

end Moldavanskii1163
