import Moldavanskii1163.ExactModP
import Moldavanskii1163.Equivariant

/-!
# The core argument

`G = ⟨X | r ^ n⟩` with `n ≥ 2` (with the relation-module exactness input for `r ^ n` and the conclusion of
Lyndon's identity theorem for `(r, n)`), `H ≤ G` torsion-free with `H ∩ ⟨⟨r̄⟩⟩ = 1`.  Then `H`
is free.

* `augIdeal_projective`: for a prime `p ∣ n`, the augmentation ideal of `𝔽_p[H]` is projective.
  This is the assembly of all the previous modules through `Homological.projective_ker`, and it
  is proved here from the lemma statements.
* `core`: the conclusion, via the Dunwoody–Serre hypothesis.

(C1) (Karrass–Magnus–Solitar) is *not* used in this file.
-/

namespace Moldavanskii1163

open MonoidAlgebra

universe u

variable {X : Type u}

/-- For a prime `p ∣ n`, a group `H` mapping injectively to `G = ⟨X | r ^ n⟩` and to
`Γ = ⟨X | r⟩` has projective augmentation ideal over `𝔽_p`. -/
theorem augIdeal_projective (r : FreeGroup X) (n : ℕ)
    (hC2 : RelationModuleSequenceAt ({r ^ n} : Set (FreeGroup X))) (hL : LyndonIdentityAt r n) (p : ℕ) [Fact p.Prime] (hp : p ∣ n)
    {H : Type*} [Group H] (ι : H →* OneRel (r ^ n)) (hι : Function.Injective ι)
    (hπι : Function.Injective ((oneRelProj r n).comp ι)) :
    Module.Projective (MonoidAlgebra (ZMod p) H) (augIdeal (ZMod p) H) := by
  have hn : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hp
  have : Module.Free (MonoidAlgebra (ZMod p) H)
      (RepMod (smulRep (ZMod p) ι (X →₀ MonoidAlgebra (ZMod p) (OneRel (r ^ n))))) :=
    free_smulRep_finsupp (ZMod p) ι hι X
  have : Module.Free (MonoidAlgebra (ZMod p) H)
      (RepMod (smulRep (ZMod p) ι (MonoidAlgebra (ZMod p) (OneRel (r ^ n))))) :=
    free_smulRep_monoidAlgebra (ZMod p) ι hι
  have : Module.Free (MonoidAlgebra (ZMod p) H)
      (RepMod (smulRep (ZMod p) ((oneRelProj r n).comp ι)
        (X →₀ MonoidAlgebra (ZMod p) (OneRel r)))) :=
    free_smulRep_finsupp (ZMod p) _ hπι X
  have : Module.Free (MonoidAlgebra (ZMod p) H)
      (RepMod (smulRep (ZMod p) ((oneRelProj r n).comp ι)
        (MonoidAlgebra (ZMod p) (OneRel r)))) :=
    free_smulRep_monoidAlgebra (ZMod p) _ hπι
  have key := Homological.projective_ker (A := MonoidAlgebra (ZMod p) H)
    (repModHom (permRep (ZMod p) (cosetAct r n ι)) (smulRep (ZMod p) ι _)
      (d2 (ZMod p) r n) (d2_equivariant (ZMod p) r n ι))
    (repModHom (smulRep (ZMod p) ι _) (smulRep (ZMod p) ι _)
      ((d1 (ZMod p) (oneRelMk (r ^ n))).restrictScalars (ZMod p))
      (d1_equivariant (ZMod p) (oneRelMk (r ^ n)) ι))
    (repModHom (smulRep (ZMod p) ι _) (Representation.trivial (ZMod p) H (ZMod p))
      (augL (ZMod p) (OneRel (r ^ n))) (augL_equivariant (ZMod p) ι))
    (repModHom (smulRep (ZMod p) ((oneRelProj r n).comp ι) _)
      (smulRep (ZMod p) ((oneRelProj r n).comp ι) _)
      ((d1 (ZMod p) (oneRelMk r)).restrictScalars (ZMod p))
      (d1_equivariant (ZMod p) (oneRelMk r) ((oneRelProj r n).comp ι)))
    (repModHom (smulRep (ZMod p) ((oneRelProj r n).comp ι) _)
      (Representation.trivial (ZMod p) H (ZMod p))
      (augL (ZMod p) (OneRel r)) (augL_equivariant (ZMod p) ((oneRelProj r n).comp ι)))
    (repModHom (smulRep (ZMod p) ι _) (smulRep (ZMod p) ((oneRelProj r n).comp ι) _)
      (phi1 (ZMod p) r n) (phi1_equivariant (ZMod p) r n ι))
    (repModHom (smulRep (ZMod p) ι _) (smulRep (ZMod p) ((oneRelProj r n).comp ι) _)
      (phi0 (ZMod p) r n) (phi0_equivariant (ZMod p) r n ι))
    (fun a b hab => d2_injective_modp p r n hC2 hL hab)
    (fun u => d1_d2 (ZMod p) r n u)
    (fun v hv => exact_d2_d1_modp p r n hC2 v hv)
    (fun v => augL_d1 (ZMod p) (oneRelMk (r ^ n)) v)
    (fun c hc => exists_d1_eq_of_augL_eq_zero (ZMod p) (oneRelMk (r ^ n))
      (oneRelMk_surjective _) c hc)
    (fun c => augL_surjective (ZMod p) (OneRel (r ^ n)) c)
    (fun w => augL_d1 (ZMod p) (oneRelMk r) w)
    (fun c => augL_phi0 (ZMod p) r n c)
    (fun v => d1_phi1 (ZMod p) r n v)
    (fun u => phi1_d2 (ZMod p) r n hn u)
    (augMod (ZMod p) H) (augMod_surjective (ZMod p) H)
  rw [ker_augMod] at key
  exact key

/-- **The core theorem.**  Let `G = ⟨X | r ^ n⟩` with `n ≥ 2`, and assume the conclusion of
Lyndon's identity theorem for `(r, n)`.  Every torsion-free subgroup `H ≤ G` meeting the
normal closure of `r̄` trivially is free. -/
theorem core (hDS : DunwoodySerre.{u}) (r : FreeGroup X) (n : ℕ) (hn : 2 ≤ n)
    (hC2 : RelationModuleSequenceAt ({r ^ n} : Set (FreeGroup X))) (hL : LyndonIdentityAt r n)
    (H : Subgroup (OneRel (r ^ n)))
    (htf : ∀ h : H, IsOfFinOrder h → h = 1)
    (hH : H ⊓ Subgroup.normalClosure ({oneRelMk (r ^ n) r} : Set (OneRel (r ^ n))) = ⊥) :
    IsFreeGroup H := by
  have : Fact (n.minFac).Prime := ⟨Nat.minFac_prime (by omega)⟩
  refine hDS (ZMod n.minFac) H htf
    (augIdeal_projective r n hC2 hL n.minFac (Nat.minFac_dvd n) H.subtype
      H.subtype_injective ?_)
  rw [injective_iff_map_eq_one]
  intro h hh
  have hmem : (h : OneRel (r ^ n)) ∈
      H ⊓ Subgroup.normalClosure ({oneRelMk (r ^ n) r} : Set (OneRel (r ^ n))) :=
    ⟨h.2, by rw [← ker_oneRelProj]; exact hh⟩
  rw [hH] at hmem
  exact Subtype.ext (Subgroup.mem_bot.mp hmem)

end Moldavanskii1163
