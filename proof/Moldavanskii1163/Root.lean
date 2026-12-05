import Moldavanskii1163.Hypotheses

/-!
# Roots and supports in free groups (§2, steps 1–2 of the paper)

Every non-trivial `s ∈ F(X)` is conjugate to `r ^ n` with `n ≥ 1` and `r` non-trivial,
cyclically reduced and not a proper power; and `r` only involves finitely many letters, so it
lives in `F(S)` for a finite `S ⊆ X`.  Purely combinatorial; uses mathlib's
`FreeGroup.IsCyclicallyReduced`, `FreeGroup.reduceCyclically` and
`reduceCyclically.reduce_flatten_replicate`.
-/

namespace Moldavanskii1163

universe u

variable {X : Type u}

theorem isCycRed_one : IsCycRed (1 : FreeGroup X) :=
  ⟨[], FreeGroup.IsCyclicallyReduced.nil, rfl⟩

theorem isCycRed_of (x : X) : IsCycRed (FreeGroup.of x) :=
  ⟨[(x, true)], FreeGroup.IsCyclicallyReduced.singleton, rfl⟩

/-- With decidable equality, `IsCycRed r` says that the reduced word of `r` is cyclically
reduced. -/
theorem isCycRed_iff_toWord [DecidableEq X] (r : FreeGroup X) :
    IsCycRed r ↔ FreeGroup.IsCyclicallyReduced r.toWord := by
  constructor
  · rintro ⟨L, hL, rfl⟩
    rw [FreeGroup.toWord_mk, hL.isReduced.reduce_eq]
    exact hL
  · intro h
    exact ⟨r.toWord, h, FreeGroup.mk_toWord⟩

/-- Every element is conjugate to a cyclically reduced one. -/
theorem exists_isCycRed_conj (s : FreeGroup X) :
    ∃ c t : FreeGroup X, IsCycRed t ∧ s = c * t * c⁻¹ := by
  classical
  refine ⟨FreeGroup.mk (FreeGroup.reduceCyclically.conjugator s.toWord),
    FreeGroup.mk (FreeGroup.reduceCyclically s.toWord),
    ⟨_, FreeGroup.reduceCyclically.isCyclicallyReduced FreeGroup.isReduced_toWord, rfl⟩, ?_⟩
  rw [FreeGroup.inv_mk, FreeGroup.mul_mk, FreeGroup.mul_mk,
    FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically, FreeGroup.mk_toWord]

/-- Powers of a cyclically reduced word: no cancellation. -/
theorem toWord_pow_of_isCycRed [DecidableEq X] {t : FreeGroup X} (ht : IsCycRed t) (m : ℕ) :
    (t ^ m).toWord = (List.replicate m t.toWord).flatten := by
  rw [FreeGroup.toWord_pow]
  exact (((isCycRed_iff_toWord t).mp ht).flatten_replicate m).isReduced.reduce_eq

/-- The exponent of a root of `s ≠ 1` is bounded by the length of `s`. -/
theorem exponent_le_norm [DecidableEq X] {s t : FreeGroup X} {m : ℕ} (hs : s ≠ 1)
    (h : t ^ m = s) : m ≤ s.norm := by
  subst h
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Nat.zero_le _
  have hrc : FreeGroup.reduceCyclically t.toWord ≠ [] := by
    intro h0
    apply hs
    have h1 := FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically t.toWord
    rw [h0, List.append_nil] at h1
    have ht : t = 1 := by
      rw [← FreeGroup.mk_toWord (x := t), ← h1, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk,
        mul_inv_cancel]
    rw [ht, one_pow]
  have hlen : 1 ≤ (FreeGroup.reduceCyclically t.toWord).length :=
    List.length_pos_iff.mpr hrc
  rw [FreeGroup.norm, FreeGroup.toWord_pow,
    FreeGroup.reduceCyclically.reduce_flatten_replicate FreeGroup.isReduced_toWord,
    if_neg hm.ne']
  simp only [List.length_append, List.length_flatten, List.map_replicate, List.sum_replicate,
    smul_eq_mul]
  nlinarith

theorem IsProperPower.conj {t : FreeGroup X} (c : FreeGroup X) (h : IsProperPower t) :
    IsProperPower (c * t * c⁻¹) := by
  obtain ⟨u, m, hm, rfl⟩ := h
  exact ⟨c * u * c⁻¹, m, hm, by rw [conj_pow]⟩

theorem IsProperPower.map {Y : Type*} (f : Y → X) {t : FreeGroup Y} (h : IsProperPower t) :
    IsProperPower (FreeGroup.map f t) := by
  obtain ⟨u, m, hm, rfl⟩ := h
  exact ⟨FreeGroup.map f u, m, hm, by rw [map_pow]⟩

/-- An injective change of alphabet preserves and reflects reduced words. -/
theorem isReduced_map_iff {Y : Type*} (f : Y → X) (hf : Function.Injective f)
    (L : List (Y × Bool)) :
    FreeGroup.IsReduced (L.map fun x => (f x.1, x.2)) ↔ FreeGroup.IsReduced L := by
  simp only [FreeGroup.IsReduced, List.isChain_map, hf.eq_iff]

/-- An injective change of alphabet preserves and reflects cyclically reduced words. -/
theorem isCyclicallyReduced_map_iff {Y : Type*} (f : Y → X) (hf : Function.Injective f)
    (L : List (Y × Bool)) :
    FreeGroup.IsCyclicallyReduced (L.map fun x => (f x.1, x.2)) ↔
      FreeGroup.IsCyclicallyReduced L := by
  simp only [FreeGroup.isCyclicallyReduced_iff, isReduced_map_iff f hf, List.getLast?_map,
    List.head?_map, Option.mem_def, Option.map_eq_some_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun a ha b hb hab => ?_⟩
    exact h2 _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ (congrArg f hab)
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    exact h2 a ha b hb (hf hab)

/-- The reduced word of the image under an injective change of alphabet (missing in mathlib). -/
theorem toWord_map {Y : Type*} [DecidableEq X] [DecidableEq Y] (f : Y → X)
    (hf : Function.Injective f) (t : FreeGroup Y) :
    (FreeGroup.map f t).toWord = t.toWord.map fun x => (f x.1, x.2) := by
  conv_lhs => rw [← FreeGroup.mk_toWord (x := t), FreeGroup.map.mk, FreeGroup.toWord_mk]
  exact ((isReduced_map_iff f hf _).mpr FreeGroup.isReduced_toWord).reduce_eq

/-- Cyclic reducedness is reflected by injective changes of alphabet. -/
theorem IsCycRed.of_map {Y : Type*} (f : Y → X) (hf : Function.Injective f) {t : FreeGroup Y}
    (h : IsCycRed (FreeGroup.map f t)) : IsCycRed t := by
  classical
  rw [isCycRed_iff_toWord, toWord_map f hf] at h
  rw [isCycRed_iff_toWord]
  exact (isCyclicallyReduced_map_iff f hf _).mp h

/-- Root extraction without conjugation: `s ≠ 1` is `r ^ n` with `n ≥ 1` and `r` non-trivial
and not a proper power.  (`n` is the largest exponent of a root of `s`; it exists because the
exponents are bounded by the length of `s`.) -/
theorem exists_root_pow (s : FreeGroup X) (hs : s ≠ 1) :
    ∃ (r : FreeGroup X) (n : ℕ), 1 ≤ n ∧ r ≠ 1 ∧ ¬ IsProperPower r ∧ s = r ^ n := by
  classical
  let P : ℕ → Prop := fun m => ∃ t : FreeGroup X, t ^ m = s
  have hP1 : P 1 := ⟨s, pow_one s⟩
  have hbound : ∀ m, P m → m ≤ s.norm := fun m ⟨t, ht⟩ => exponent_le_norm hs ht
  have hPn : P (Nat.findGreatest P s.norm) := Nat.findGreatest_spec (hbound 1 hP1) hP1
  have h1n : 1 ≤ Nat.findGreatest P s.norm := Nat.le_findGreatest (hbound 1 hP1) hP1
  obtain ⟨r, hr⟩ := hPn
  refine ⟨r, Nat.findGreatest P s.norm, h1n, ?_, ?_, hr.symm⟩
  · rintro rfl
    exact hs (by rw [← hr, one_pow])
  · rintro ⟨u, k, hk, rfl⟩
    have hPkn : P (k * Nat.findGreatest P s.norm) := ⟨u, by rw [pow_mul, hr]⟩
    have hle : k * Nat.findGreatest P s.norm ≤ Nat.findGreatest P s.norm :=
      Nat.le_findGreatest (hbound _ hPkn) hPkn
    nlinarith

/-- **§2 step 1.**  `s ≠ 1` is conjugate to `r ^ n`, `n ≥ 1`, `r` non-trivial, cyclically
reduced, not a proper power. -/
theorem exists_root (s : FreeGroup X) (hs : s ≠ 1) :
    ∃ (c r : FreeGroup X) (n : ℕ),
      1 ≤ n ∧ r ≠ 1 ∧ IsCycRed r ∧ ¬ IsProperPower r ∧ s = c * r ^ n * c⁻¹ := by
  obtain ⟨t, n, hn, ht, hpp, rfl⟩ := exists_root_pow s hs
  obtain ⟨c, r, hcyc, rfl⟩ := exists_isCycRed_conj t
  refine ⟨c, r, n, hn, ?_, hcyc, fun h => hpp (h.conj c), conj_pow⟩
  rintro rfl
  exact ht (by group)

/-- An element of a free group involves only finitely many letters. -/
theorem exists_finite_support (r : FreeGroup X) :
    ∃ S : Set X, S.Finite ∧ ∃ r₀ : FreeGroup S, FreeGroup.map Subtype.val r₀ = r := by
  induction r using FreeGroup.induction_on with
  | C1 => exact ⟨∅, Set.finite_empty, 1, map_one _⟩
  | of x => exact ⟨{x}, Set.finite_singleton x, FreeGroup.of ⟨x, rfl⟩, FreeGroup.map.of⟩
  | inv_of x ih =>
    obtain ⟨S, hS, r₀, h⟩ := ih
    exact ⟨S, hS, r₀⁻¹, by rw [map_inv, h]⟩
  | mul a b iha ihb =>
    obtain ⟨S, hS, a₀, rfl⟩ := iha
    obtain ⟨T, hT, b₀, rfl⟩ := ihb
    refine ⟨S ∪ T, hS.union hT,
      FreeGroup.map (Set.inclusion Set.subset_union_left) a₀ *
        FreeGroup.map (Set.inclusion Set.subset_union_right) b₀, ?_⟩
    rw [map_mul, FreeGroup.map.comp, FreeGroup.map.comp]
    rfl

/-- **§2 steps 1–2 combined**: the standard form of a non-trivial relator. -/
theorem exists_standard_form (s : FreeGroup X) (hs : s ≠ 1) :
    ∃ (S : Set X) (r₀ : FreeGroup S) (n : ℕ) (c : FreeGroup X),
      S.Finite ∧ 1 ≤ n ∧ r₀ ≠ 1 ∧ IsCycRed r₀ ∧ ¬ IsProperPower r₀ ∧
        s = c * (FreeGroup.map Subtype.val r₀) ^ n * c⁻¹ := by
  obtain ⟨c, r, n, hn, hr, hcyc, hpp, hs_eq⟩ := exists_root s hs
  obtain ⟨S, hS, r₀, rfl⟩ := exists_finite_support r
  refine ⟨S, r₀, n, c, hS, hn, ?_, hcyc.of_map _ Subtype.val_injective,
    fun h => hpp (h.map _), hs_eq⟩
  rintro rfl
  exact hr (map_one _)

end Moldavanskii1163
