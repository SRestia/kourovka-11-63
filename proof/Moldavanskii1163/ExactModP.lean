import Moldavanskii1163.ExactInt
import Moldavanskii1163.Homological

/-!
# Exactness of `𝒞` over `ZMod p`

The cited theorems (C2), (C3) are statements over `ℤ`.  Here the two facts we need over
`k = ZMod p` — injectivity of `∂₂` and exactness at `⊕ k[G]·eₓ` — are *derived* from the
integral ones, by the diagram chases `ModP.injective_of_exact` and `ModP.exact_of_exact`
(which only use that `ℤ[G]` and `ℤ` have no `p`-torsion).  No flatness, `Tor` or splitting
argument is needed.
-/

namespace Moldavanskii1163

open MonoidAlgebra

universe u

variable {X : Type u} (p : ℕ) [Fact p.Prime]

/-- Reduction mod `p` on `ℤ[G]`. -/
noncomputable def red0 (G : Type*) [Group G] : MonoidAlgebra ℤ G →+* MonoidAlgebra (ZMod p) G :=
  MonoidAlgebra.mapRingHom G (Int.castRingHom (ZMod p))

/-- Reduction mod `p` on `⊕ₓ ℤ[G]·eₓ`. -/
noncomputable def red1 (X : Type*) (G : Type*) [Group G] :
    (X →₀ MonoidAlgebra ℤ G) →+ (X →₀ MonoidAlgebra (ZMod p) G) :=
  Finsupp.mapRange.addMonoidHom (red0 p G).toAddMonoidHom

/-- Reduction mod `p` on `ℤ[S]`. -/
noncomputable def red2 (S : Type*) : (S →₀ ℤ) →+ (S →₀ ZMod p) :=
  Finsupp.mapRange.addMonoidHom (Int.castAddHom (ZMod p))

section Reductions

variable (G : Type*) [Group G] (S : Type*)

theorem red0_surjective : Function.Surjective (red0 p G) :=
  MonoidAlgebra.map_surjective (Int.castRingHom (ZMod p)).toAddMonoidHom
    (ZMod.intCast_surjective (n := p))

theorem red1_surjective : Function.Surjective (red1 p X G) :=
  Finsupp.mapRange_surjective _ (map_zero _) (red0_surjective p G)

theorem red2_surjective : Function.Surjective (red2 p S) :=
  Finsupp.mapRange_surjective _ (map_zero _) (ZMod.intCast_surjective (n := p))

/-- Coefficientwise division by `p` on `ℤ[G]` (exact on the kernel of `red0`). -/
private noncomputable def divP (a : MonoidAlgebra ℤ G) : MonoidAlgebra ℤ G :=
  MonoidAlgebra.ofCoeff (a.coeff.mapRange (fun z : ℤ => z / (p : ℤ)) (Int.zero_ediv _))

omit [Fact p.Prime] in
private theorem divP_zero : divP p G 0 = 0 := by
  ext g
  simp [divP]

private theorem nsmul_divP (a : MonoidAlgebra ℤ G) (ha : red0 p G a = 0) :
    p • divP p G a = a := by
  ext g
  have h : ((a.coeff g : ℤ) : ZMod p) = 0 := by
    have h' := congrArg (fun b : MonoidAlgebra (ZMod p) G => b.coeff g) ha
    simpa [red0] using h'
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  rw [MonoidAlgebra.coeff_smul_apply]
  change p • (a.coeff g / (p : ℤ)) = a.coeff g
  rw [nsmul_eq_mul]
  exact Int.mul_ediv_cancel' h

theorem red0_eq_zero (a : MonoidAlgebra ℤ G) (ha : red0 p G a = 0) : ∃ a', a = p • a' :=
  ⟨divP p G a, (nsmul_divP p G a ha).symm⟩

theorem red1_eq_zero (v : X →₀ MonoidAlgebra ℤ G) (hv : red1 p X G v = 0) :
    ∃ v', v = p • v' := by
  refine ⟨v.mapRange (divP p G) (divP_zero p G), ?_⟩
  ext x : 1
  have hx : red0 p G (v x) = 0 := by
    have h' := DFunLike.congr_fun hv x
    simpa [red1] using h'
  rw [Finsupp.smul_apply, Finsupp.mapRange_apply, nsmul_divP p G _ hx]

theorem nsmul_modp_eq_zero_finsupp (b : S →₀ ZMod p) : p • b = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]

theorem nsmul_modp_eq_zero_fox (b : X →₀ MonoidAlgebra (ZMod p) G) : p • b = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]

theorem torsionFree_monoidAlgebra_int (a : MonoidAlgebra ℤ G) (ha : p • a = 0) : a = 0 := by
  ext g
  have h : p • a.coeff g = 0 := congrArg (fun b : MonoidAlgebra ℤ G => b.coeff g) ha
  rw [nsmul_eq_mul] at h
  rcases mul_eq_zero.mp h with h | h
  · exact absurd (Int.natCast_eq_zero.mp h) (Fact.out : p.Prime).ne_zero
  · exact h

theorem red0_d1 (q : FreeGroup X →* G) (v : X →₀ MonoidAlgebra ℤ G) :
    red0 p G (d1 ℤ q v) = d1 (ZMod p) q (red1 p X G v) :=
  (d1_mapRange_mapRingHom (Int.castRingHom (ZMod p)) q v).symm

/-- The cokernel of `∂₁` over `ℤ` (which is `ℤ`) has no `p`-torsion. -/
theorem d1_saturated (q : FreeGroup X →* G) (hq : Function.Surjective q)
    (c : MonoidAlgebra ℤ G) (v : X →₀ MonoidAlgebra ℤ G) (h : d1 ℤ q v = p • c) :
    ∃ v', d1 ℤ q v' = c := by
  refine exists_d1_eq_of_augL_eq_zero ℤ q hq c ?_
  have h0 := congrArg (augL ℤ G) h
  rw [augL_d1, map_nsmul, nsmul_eq_mul] at h0
  rcases mul_eq_zero.mp h0.symm with h1 | h1
  · exact absurd (Int.natCast_eq_zero.mp h1) (Fact.out : p.Prime).ne_zero
  · exact h1

end Reductions

variable (r : FreeGroup X) (n : ℕ)

theorem red1_d2 (c : (OneRel (r ^ n) ⧸ rootSubgroup r n) →₀ ℤ) :
    red1 p X (OneRel (r ^ n)) (d2 ℤ r n c) = d2 (ZMod p) r n (red2 p _ c) := by
  have hrel : red1 p X (OneRel (r ^ n)) (relVec ℤ r n) = relVec (ZMod p) r n :=
    mapRange_foxD_mapRingHom (Int.castRingHom (ZMod p)) (oneRelMk (r ^ n)) (r ^ n)
  have hsmul : ∀ (g : OneRel (r ^ n)) (v : X →₀ MonoidAlgebra ℤ (OneRel (r ^ n))),
      red1 p X (OneRel (r ^ n)) (MonoidAlgebra.of ℤ _ g • v) =
        MonoidAlgebra.of (ZMod p) _ g • red1 p X (OneRel (r ^ n)) v := by
    intro g v
    have h := fox_mapRange_ringHom_smul (red0 p (OneRel (r ^ n))) (MonoidAlgebra.of ℤ _ g) v
    rw [red0, fox_mapRingHom_of] at h
    exact h
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | add c d hc hd => rw [map_add, map_add, map_add, map_add, hc, hd]
  | single c a =>
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
    have h2 : red2 p (OneRel (r ^ n) ⧸ rootSubgroup r n)
        (Finsupp.single (QuotientGroup.mk (s := rootSubgroup r n) g) a) =
        Finsupp.single (QuotientGroup.mk (s := rootSubgroup r n) g) (a : ZMod p) := by
      simp [red2]
    rw [h2, d2_single, d2_single, map_zsmul, hsmul, hrel, Int.cast_smul_eq_zsmul]

/-- **Injectivity of `∂₂` over `ZMod p`.** -/
theorem d2_injective_modp (hC2 : RelationModuleSequenceAt ({r ^ n} : Set (FreeGroup X)))
    (hL : LyndonIdentityAt r n) : Function.Injective (d2 (ZMod p) r n) :=
  ModP.injective_of_exact p (d2 ℤ r n).toAddMonoidHom (d1 ℤ (oneRelMk (r ^ n))).toAddMonoidHom
    (d2 (ZMod p) r n).toAddMonoidHom (red2 p _) (red1 p X (OneRel (r ^ n)))
    (red2_surjective p _) (nsmul_modp_eq_zero_finsupp p _) (red1_eq_zero p _)
    (red1_d2 p r n) (d2_injective_int r n hC2 hL) (d1_d2 ℤ r n) (exact_d2_d1_int r n hC2)
    (torsionFree_monoidAlgebra_int p _)

/-- **Exactness of `𝒞` at `⊕ k[G]·eₓ` over `k = ZMod p`.** -/
theorem exact_d2_d1_modp (hC2 : RelationModuleSequenceAt ({r ^ n} : Set (FreeGroup X)))
    (v : X →₀ MonoidAlgebra (ZMod p) (OneRel (r ^ n)))
    (hv : d1 (ZMod p) (oneRelMk (r ^ n)) v = 0) :
    ∃ c, d2 (ZMod p) r n c = v :=
  ModP.exact_of_exact p (d2 ℤ r n).toAddMonoidHom (d1 ℤ (oneRelMk (r ^ n))).toAddMonoidHom
    (d2 (ZMod p) r n).toAddMonoidHom (d1 (ZMod p) (oneRelMk (r ^ n))).toAddMonoidHom
    (red2 p _) (red1 p X (OneRel (r ^ n))) (red0 p (OneRel (r ^ n))).toAddMonoidHom
    (red1_surjective p _) (nsmul_modp_eq_zero_fox p _) (red0_eq_zero p _)
    (red1_d2 p r n) (red0_d1 p _ (oneRelMk (r ^ n))) (exact_d2_d1_int r n hC2)
    (d1_saturated p _ (oneRelMk (r ^ n)) (oneRelMk_surjective _)) v hv

end Moldavanskii1163
