import Moldavanskii1163.Complex

/-!
# The complexes as complexes of `k[H]`-modules

Let `ι : H → G = ⟨X | r ^ n⟩` be a group homomorphism (in the application: the inclusion of a
subgroup).  `H` acts `k`-linearly on every term of `𝒞` (through `ι`) and of `𝒟` (through
`π ∘ ι`), and all the maps of `Complex.lean` are equivariant.
-/

namespace Moldavanskii1163

open MonoidAlgebra

universe u

variable {X : Type u} (k : Type*) [CommRing k] {H : Type*} [Group H]

section Generic

variable {K : Type*} [Group K]

theorem d1_equivariant (q : FreeGroup X →* K) (j : H →* K) (h : H)
    (v : X →₀ MonoidAlgebra k K) :
    d1 k q (smulRep k j (X →₀ MonoidAlgebra k K) h v) =
      smulRep k j (MonoidAlgebra k K) h (d1 k q v) := by
  simp [smulRep_apply]

theorem augL_equivariant (j : H →* K) (h : H) (a : MonoidAlgebra k K) :
    augL k K (smulRep k j (MonoidAlgebra k K) h a) =
      Representation.trivial k H k h (augL k K a) := by
  rw [smulRep_apply, smul_eq_mul, augL_mul, augL_of, one_mul, Representation.trivial_apply]

end Generic

variable (r : FreeGroup X) (n : ℕ) (ι : H →* OneRel (r ^ n))

/-- The action of `H` on the cosets `G/C` through `ι`. -/
noncomputable def cosetAct : H →* Equiv.Perm (OneRel (r ^ n) ⧸ rootSubgroup r n) :=
  (MulAction.toPermHom (OneRel (r ^ n)) (OneRel (r ^ n) ⧸ rootSubgroup r n)).comp ι

theorem cosetAct_mk (h : H) (g : OneRel (r ^ n)) :
    cosetAct r n ι h (QuotientGroup.mk g) = QuotientGroup.mk (ι h * g) :=
  rfl

theorem d2_equivariant (h : H) (c : (OneRel (r ^ n) ⧸ rootSubgroup r n) →₀ k) :
    d2 k r n (permRep k (cosetAct r n ι) h c) =
      smulRep k ι (X →₀ MonoidAlgebra k (OneRel (r ^ n))) h (d2 k r n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single c a =>
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
    rw [permRep_single, cosetAct_mk, d2_single, d2_single, smulRep_apply, map_mul, mul_smul,
      smul_comm]

theorem phi0_equivariant (h : H) (a : MonoidAlgebra k (OneRel (r ^ n))) :
    phi0 k r n (smulRep k ι (MonoidAlgebra k (OneRel (r ^ n))) h a) =
      smulRep k ((oneRelProj r n).comp ι) (MonoidAlgebra k (OneRel r)) h (phi0 k r n a) := by
  rw [smulRep_apply, smulRep_apply, smul_eq_mul, smul_eq_mul, phi0_mul, phi0_of,
    MonoidHom.comp_apply]

theorem phi1_equivariant (h : H) (v : X →₀ MonoidAlgebra k (OneRel (r ^ n))) :
    phi1 k r n (smulRep k ι (X →₀ MonoidAlgebra k (OneRel (r ^ n))) h v) =
      smulRep k ((oneRelProj r n).comp ι) (X →₀ MonoidAlgebra k (OneRel r)) h
        (phi1 k r n v) := by
  rw [smulRep_apply, smulRep_apply, phi1_smul, phi0_of, MonoidHom.comp_apply]

end Moldavanskii1163
