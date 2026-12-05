import Moldavanskii1163.Complex

/-!
# Exactness of `𝒞` over `ℤ`, from the hypotheses (C2) and (C3)

* `exact_d2_d1_int`: `ker ∂₁ ⊆ im ∂₂` over `ℤ` — from (C2), second part, because every element
  of `R = ⟨⟨rⁿ⟩⟩` is a product of conjugates of `r^{±n}` and the Fox derivative turns such a
  product into `∂₂` of the corresponding element of `ℤ[G/C]` (`foxD_conjProd`).
* `d2_injective_int`: `∂₂` is injective over `ℤ` — from (C2), first part, and Lyndon's identity
  theorem (C3).
-/

namespace Moldavanskii1163

open MonoidAlgebra

universe u

variable {X : Type u} (k : Type*) [CommRing k] (r : FreeGroup X) (n : ℕ)

/-- The product of conjugates of powers of the relator attached to a list. -/
def conjProd (L : List (FreeGroup X × ℤ)) : FreeGroup X :=
  (L.map fun p => (p.1 * r ^ n * p.1⁻¹) ^ p.2).prod

/-- The element of `k[G/C]` attached to a list. -/
noncomputable def cosetSum (L : List (FreeGroup X × ℤ)) :
    (OneRel (r ^ n) ⧸ rootSubgroup r n) →₀ k :=
  (L.map fun p =>
    Finsupp.single (QuotientGroup.mk (s := rootSubgroup r n) (oneRelMk (r ^ n) p.1))
      (p.2 : k)).sum

@[simp]
theorem conjProd_nil : conjProd r n [] = 1 :=
  rfl

@[simp]
theorem conjProd_cons (p : FreeGroup X × ℤ) (L : List (FreeGroup X × ℤ)) :
    conjProd r n (p :: L) = (p.1 * r ^ n * p.1⁻¹) ^ p.2 * conjProd r n L := by
  simp only [conjProd, List.map_cons, List.prod_cons]

theorem conjProd_append (L L' : List (FreeGroup X × ℤ)) :
    conjProd r n (L ++ L') = conjProd r n L * conjProd r n L' := by
  simp only [conjProd, List.map_append, List.prod_append]

@[simp]
theorem cosetSum_nil : cosetSum k r n [] = 0 :=
  rfl

@[simp]
theorem cosetSum_cons (p : FreeGroup X × ℤ) (L : List (FreeGroup X × ℤ)) :
    cosetSum k r n (p :: L) =
      Finsupp.single (QuotientGroup.mk (s := rootSubgroup r n) (oneRelMk (r ^ n) p.1))
        (p.2 : k) + cosetSum k r n L := by
  simp only [cosetSum, List.map_cons, List.sum_cons]

theorem cosetSum_append (L L' : List (FreeGroup X × ℤ)) :
    cosetSum k r n (L ++ L') = cosetSum k r n L + cosetSum k r n L' := by
  simp only [cosetSum, List.map_append, List.sum_append]

theorem conj_mem_relKer (u : FreeGroup X) : u * r ^ n * u⁻¹ ∈ relKer (r ^ n) :=
  Subgroup.normalClosure_normal.conj_mem _
    (Subgroup.subset_normalClosure (Set.mem_singleton _)) u

theorem conjProd_mem_relKer (L : List (FreeGroup X × ℤ)) : conjProd r n L ∈ relKer (r ^ n) := by
  refine Subgroup.list_prod_mem _ fun x hx => ?_
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
  exact Subgroup.zpow_mem _ (conj_mem_relKer r n p.1) p.2

/-- Every element of the normal closure of `rⁿ` is a product of conjugates of `r^{±n}`. -/
theorem exists_conjProd_of_mem_relKer {w : FreeGroup X} (hw : w ∈ relKer (r ^ n)) :
    ∃ L : List (FreeGroup X × ℤ), conjProd r n L = w := by
  have hgen : ∀ x ∈ Group.conjugatesOfSet ({r ^ n} : Set (FreeGroup X)),
      ∃ u : FreeGroup X, u * r ^ n * u⁻¹ = x := by
    intro x hx
    obtain ⟨a, ha, hax⟩ := Group.mem_conjugatesOfSet_iff.mp hx
    rw [Set.mem_singleton_iff] at ha
    subst ha
    exact isConj_iff.mp hax
  change w ∈ Subgroup.closure (Group.conjugatesOfSet ({r ^ n} : Set (FreeGroup X))) at hw
  induction hw using Subgroup.closure_induction'' with
  | mem x hx =>
    obtain ⟨u, rfl⟩ := hgen x hx
    exact ⟨[(u, 1)], by simp⟩
  | inv_mem x hx =>
    obtain ⟨u, rfl⟩ := hgen x hx
    exact ⟨[(u, -1)], by simp⟩
  | one => exact ⟨[], rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨L, rfl⟩ := hx
    obtain ⟨L', rfl⟩ := hy
    exact ⟨L ++ L', conjProd_append r n L L'⟩

/-- Every element of `k[G/C]` in the image of `ℤ[G/C]` comes from a list; over `ℤ`, every
element does. -/
theorem exists_cosetSum_eq (c : (OneRel (r ^ n) ⧸ rootSubgroup r n) →₀ ℤ) :
    ∃ L : List (FreeGroup X × ℤ), cosetSum ℤ r n L = c := by
  induction c using Finsupp.induction_linear with
  | zero => exact ⟨[], rfl⟩
  | add c d hc hd =>
    obtain ⟨L, rfl⟩ := hc
    obtain ⟨L', rfl⟩ := hd
    exact ⟨L ++ L', cosetSum_append ℤ r n L L'⟩
  | single c a =>
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
    obtain ⟨u, rfl⟩ := oneRelMk_surjective (r ^ n) g
    exact ⟨[(u, a)], by simp⟩

/-- The Fox derivative of a product of conjugates of powers of the relator is `∂₂` of the
corresponding element of `k[G/C]`. -/
theorem foxD_conjProd (L : List (FreeGroup X × ℤ)) :
    foxD k (oneRelMk (r ^ n)) (conjProd r n L) = d2 k r n (cosetSum k r n L) := by
  induction L with
  | nil => rw [conjProd_nil, foxD_one, cosetSum_nil, map_zero]
  | cons p L ih =>
    have hq : oneRelMk (r ^ n) (p.1 * r ^ n * p.1⁻¹) = 1 :=
      (oneRelMk_eq_one_iff _ _).mpr (conj_mem_relKer r n p.1)
    have hq' : oneRelMk (r ^ n) ((p.1 * r ^ n * p.1⁻¹) ^ p.2) = 1 := by
      rw [map_zpow, hq, one_zpow]
    rw [conjProd_cons, foxD_mul_of_mem_ker _ hq', foxD_zpow_of_mem_ker _ hq,
      foxD_conj_of_mem_ker _ _ (oneRelMk_self (r ^ n)), ih, cosetSum_cons, map_add, d2_single,
      Int.cast_smul_eq_zsmul]
    rfl

/-- Unfolding of `LyndonIdentityAt` in terms of `conjProd` and `cosetSum`. -/
theorem lyndonIdentityAt_iff :
    LyndonIdentityAt r n ↔
      ∀ L : List (FreeGroup X × ℤ),
        conjProd r n L ∈ ⁅relKer (r ^ n), relKer (r ^ n)⁆ → cosetSum ℤ r n L = 0 :=
  Iff.rfl

/-- How hypothesis (C2) is used, first clause: the Fox derivative detects `[R, R]` inside
`R`.  (Proved: this checks that the hypothesis applies to `foxD` as defined in `Fox.lean`.) -/
theorem mem_commutator_of_foxD_eq_zero
    (hC2 : RelationModuleSequenceAt ({r ^ n} : Set (FreeGroup X))) {w : FreeGroup X}
    (hw : w ∈ relKer (r ^ n)) (h : foxD ℤ (oneRelMk (r ^ n)) w = 0) :
    w ∈ ⁅relKer (r ^ n), relKer (r ^ n)⁆ :=
  (hC2 _ (foxD_of _) (foxD_mul _)).1 w hw h

/-- How hypothesis (C2) is used, second clause: every element of `ker ∂₁` is the Fox
derivative of an element of `R`.  (Proved.) -/
theorem exists_foxD_eq_of_d1_eq_zero
    (hC2 : RelationModuleSequenceAt ({r ^ n} : Set (FreeGroup X)))
    (v : X →₀ MonoidAlgebra ℤ (OneRel (r ^ n))) (hv : d1 ℤ (oneRelMk (r ^ n)) v = 0) :
    ∃ w ∈ relKer (r ^ n), foxD ℤ (oneRelMk (r ^ n)) w = v :=
  (hC2 _ (foxD_of _) (foxD_mul _)).2 v ((d1_apply _ v).symm.trans hv)

/-- **Exactness of `𝒞` at `⊕ ℤ[G]·eₓ`**, from (C2). -/
theorem exact_d2_d1_int (hC2 : RelationModuleSequenceAt ({r ^ n} : Set (FreeGroup X)))
    (v : X →₀ MonoidAlgebra ℤ (OneRel (r ^ n))) (hv : d1 ℤ (oneRelMk (r ^ n)) v = 0) :
    ∃ c, d2 ℤ r n c = v := by
  obtain ⟨w, hw, rfl⟩ := exists_foxD_eq_of_d1_eq_zero r n hC2 v hv
  obtain ⟨L, rfl⟩ := exists_conjProd_of_mem_relKer r n hw
  exact ⟨cosetSum ℤ r n L, (foxD_conjProd ℤ r n L).symm⟩

/-- **Injectivity of `∂₂` over `ℤ`**, from (C2) and Lyndon's identity theorem (C3). -/
theorem d2_injective_int (hC2 : RelationModuleSequenceAt ({r ^ n} : Set (FreeGroup X)))
    (hL : LyndonIdentityAt r n) : Function.Injective (d2 ℤ r n) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  obtain ⟨L, rfl⟩ := exists_cosetSum_eq r n c
  refine (lyndonIdentityAt_iff r n).mp hL L
    (mem_commutator_of_foxD_eq_zero r n hC2 (conjProd_mem_relKer r n L) ?_)
  rw [foxD_conjProd]
  exact hc

end Moldavanskii1163
