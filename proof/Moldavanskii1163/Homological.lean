import Mathlib

/-!
# The abstract homological core

Everything here is about modules over an arbitrary ring `A`; no group theory.

* `Homological.exists_retraction`: given an exact complex `0 → C₂ → C₁ → C₀ → M → 0` with
  `C₁`, `C₀` projective, a complex `D₁ → D₀ → M` of projectives, and a chain map `C → D` over
  `id_M` whose degree-one component kills the image of `∂₂` (this is what "the degree-two
  component of the chain map is zero" means when `D₂` is dropped), the map `∂₂` is a split
  injection.  This is the comparison theorem and the homotopy `θφ ≃ id` done by hand.
* `Homological.projective_ker_of_retraction`: then `ker (C₀ → M)` is projective.
* `Homological.projective_ker_of_projective_ker`: Schanuel's lemma, in the form "if one
  projective presentation of `M` has projective kernel then so does every other one".
* `Homological.projective_ker`: the three combined.
* `ModP.injective_of_exact`, `ModP.exact_of_exact`: reduction modulo `p` of a short piece of an
  exact sequence of abelian groups, by diagram chasing (no `Tor`, no splitting).

This file is complete (no `sorry`).
-/

namespace Moldavanskii1163

namespace Homological

variable {A : Type*} [Ring A]

/-- A map out of a projective module whose image lies in the range of `f` lifts through `f`. -/
theorem exists_lift {P N N' : Type*} [AddCommGroup P] [Module A P] [AddCommGroup N] [Module A N]
    [AddCommGroup N'] [Module A N'] [Module.Projective A P]
    (f : N →ₗ[A] N') (g : P →ₗ[A] N') (h : ∀ x, ∃ y, f y = g x) :
    ∃ l : P →ₗ[A] N, ∀ x, f (l x) = g x := by
  have hg : ∀ x, g x ∈ LinearMap.range f := fun x => by
    obtain ⟨y, hy⟩ := h x
    exact ⟨y, hy⟩
  obtain ⟨l, hl⟩ := Module.projective_lifting_property f.rangeRestrict
    (g.codRestrict (LinearMap.range f) hg) f.surjective_rangeRestrict
  refine ⟨l, fun x => ?_⟩
  have := congrArg (fun m => (m x : N')) hl
  simpa using this

variable {C₂ C₁ C₀ D₁ D₀ M : Type*}
  [AddCommGroup C₂] [Module A C₂] [AddCommGroup C₁] [Module A C₁]
  [AddCommGroup C₀] [Module A C₀] [AddCommGroup D₁] [Module A D₁]
  [AddCommGroup D₀] [Module A D₀] [AddCommGroup M] [Module A M]

/-- **The split-injection lemma.**

Data: an exact sequence `0 → C₂ --d₂--> C₁ --d₁--> C₀ --ε--> M → 0` with `C₁`, `C₀`
projective; a complex `D₁ --δ₁--> D₀ --ε'--> M` with `D₁`, `D₀` projective; maps `φ₁ : C₁ → D₁`,
`φ₀ : C₀ → D₀` with `ε' φ₀ = ε`, `δ₁ φ₁ = φ₀ d₁` and `φ₁ d₂ = 0`.

Conclusion: `d₂` has a left inverse. -/
theorem exists_retraction
    [Module.Projective A C₁] [Module.Projective A C₀]
    [Module.Projective A D₁] [Module.Projective A D₀]
    (d₂ : C₂ →ₗ[A] C₁) (d₁ : C₁ →ₗ[A] C₀) (ε : C₀ →ₗ[A] M)
    (δ₁ : D₁ →ₗ[A] D₀) (ε' : D₀ →ₗ[A] M)
    (φ₁ : C₁ →ₗ[A] D₁) (φ₀ : C₀ →ₗ[A] D₀)
    (hd₂ : Function.Injective d₂)
    (hdd : ∀ u, d₁ (d₂ u) = 0)
    (hex₁ : ∀ v, d₁ v = 0 → ∃ u, d₂ u = v)
    (hex₀ : ∀ c, ε c = 0 → ∃ v, d₁ v = c)
    (hε : Function.Surjective ε)
    (hε'δ : ∀ w, ε' (δ₁ w) = 0)
    (hφε : ∀ c, ε' (φ₀ c) = ε c)
    (hφ₁ : ∀ v, δ₁ (φ₁ v) = φ₀ (d₁ v))
    (hφ₂ : ∀ u, φ₁ (d₂ u) = 0) :
    ∃ h : C₁ →ₗ[A] C₂, ∀ u, h (d₂ u) = u := by
  -- the comparison map `θ : D → C` in degrees 0 and 1
  obtain ⟨θ₀, hθ₀⟩ : ∃ θ₀ : D₀ →ₗ[A] C₀, ∀ w, ε (θ₀ w) = ε' w :=
    exists_lift ε ε' fun w => hε (ε' w)
  obtain ⟨θ₁, hθ₁⟩ : ∃ θ₁ : D₁ →ₗ[A] C₁, ∀ w, d₁ (θ₁ w) = (θ₀ ∘ₗ δ₁) w :=
    exists_lift d₁ (θ₀ ∘ₗ δ₁) fun w => hex₀ _ (by simp [hθ₀, hε'δ])
  -- the homotopy `id ≃ θ φ` in degrees 0 and 1
  obtain ⟨h₀, hh₀⟩ : ∃ h₀ : C₀ →ₗ[A] C₁, ∀ c, d₁ (h₀ c) = c - θ₀ (φ₀ c) :=
    exists_lift d₁ (LinearMap.id - θ₀ ∘ₗ φ₀) fun c => hex₀ _ (by simp [hθ₀, hφε])
  obtain ⟨h₁, hh₁⟩ : ∃ h₁ : C₁ →ₗ[A] C₂,
      ∀ v, d₂ (h₁ v) = v - θ₁ (φ₁ v) - h₀ (d₁ v) :=
    exists_lift d₂ (LinearMap.id - θ₁ ∘ₗ φ₁ - h₀ ∘ₗ d₁) fun v =>
      hex₁ _ (by simp [hθ₁, hh₀, hφ₁])
  refine ⟨h₁, fun u => hd₂ ?_⟩
  rw [hh₁]
  simp [hφ₂, hdd]

/-- If `d₂` is a split injection in an exact sequence `C₂ → C₁ → C₀ → M` with `C₁` projective,
then `ker (C₀ → M)` is projective (it is isomorphic to the direct summand `ker h` of `C₁`). -/
theorem projective_ker_of_retraction [Module.Projective A C₁]
    (d₂ : C₂ →ₗ[A] C₁) (d₁ : C₁ →ₗ[A] C₀) (ε : C₀ →ₗ[A] M) (h : C₁ →ₗ[A] C₂)
    (hh : ∀ u, h (d₂ u) = u)
    (hdd : ∀ u, d₁ (d₂ u) = 0)
    (hex₁ : ∀ v, d₁ v = 0 → ∃ u, d₂ u = v)
    (hex₀ : ∀ c, ε c = 0 → ∃ v, d₁ v = c)
    (hεd : ∀ v, ε (d₁ v) = 0) :
    Module.Projective A (LinearMap.ker ε) := by
  -- `i c = v - d₂ (h v)` for any `v` with `d₁ v = c`; `s = d₁`.
  let s : C₁ →ₗ[A] LinearMap.ker ε := d₁.codRestrict (LinearMap.ker ε) fun v => by
    simp [hεd v]
  have hs : Function.Surjective s := fun c => by
    obtain ⟨v, hv⟩ := hex₀ c.1 (LinearMap.mem_ker.mp c.2)
    exact ⟨v, Subtype.ext hv⟩
  -- the idempotent `p = id - d₂ h`
  let p : C₁ →ₗ[A] C₁ := LinearMap.id - d₂ ∘ₗ h
  have hker : ∀ v, s v = 0 → p v = 0 := fun v hv => by
    have hv' : d₁ v = 0 := by simpa [s] using congrArg Subtype.val hv
    obtain ⟨u, rfl⟩ := hex₁ v hv'
    simp [p, hh]
  -- `p` factors through `s`
  let i : LinearMap.ker ε →ₗ[A] C₁ :=
    (LinearMap.ker s).liftQ p (fun v hv => by simpa using hker v (by simpa using hv)) ∘ₗ
      (s.quotKerEquivOfSurjective hs).symm.toLinearMap
  have hi : ∀ v, i (s v) = p v := fun v => by
    have : (s.quotKerEquivOfSurjective hs).symm (s v) = Submodule.Quotient.mk v := by
      rw [LinearEquiv.symm_apply_eq]
      rfl
    simp [i, this]
  refine Module.Projective.of_split i s ?_
  ext c
  obtain ⟨v, rfl⟩ := hs c
  have hdp : d₁ (p v) = d₁ v := by simp [p, hdd]
  simp [hi, s, hdp]

/-- **Schanuel's lemma** (one half): if `ε : P → M` and `ε' : P' → M` are surjections from
projective modules and `ker ε` is projective, then `ker ε'` is projective. -/
theorem projective_ker_of_projective_ker {P P' : Type*} [AddCommGroup P] [Module A P]
    [AddCommGroup P'] [Module A P'] [Module.Projective A P] [Module.Projective A P']
    (ε : P →ₗ[A] M) (ε' : P' →ₗ[A] M) (hε : Function.Surjective ε)
    (hε' : Function.Surjective ε') (hK : Module.Projective A (LinearMap.ker ε)) :
    Module.Projective A (LinearMap.ker ε') := by
  obtain ⟨τ, hτ⟩ : ∃ τ : P →ₗ[A] P', ∀ a, ε' (τ a) = ε a := exists_lift ε' ε fun a => hε' (ε a)
  obtain ⟨σ, hσ⟩ : ∃ σ : P' →ₗ[A] P, ∀ b, ε (σ b) = ε' b := exists_lift ε ε' fun b => hε (ε' b)
  -- `ker ε'` is a retract of `ker ε × P'`
  let i : LinearMap.ker ε' →ₗ[A] LinearMap.ker ε × P' :=
    LinearMap.prod
      ((-(σ ∘ₗ (LinearMap.ker ε').subtype)).codRestrict (LinearMap.ker ε) fun b => by
        have hb : ε' b.1 = 0 := LinearMap.mem_ker.mp b.2
        simp [hσ, hb])
      (LinearMap.ker ε').subtype
  let s : LinearMap.ker ε × P' →ₗ[A] LinearMap.ker ε' :=
    (LinearMap.snd A _ _ - τ ∘ₗ ((LinearMap.ker ε).subtype ∘ₗ LinearMap.fst A _ _ +
        σ ∘ₗ LinearMap.snd A _ _)).codRestrict (LinearMap.ker ε') fun x => by
      have hx : ε x.1.1 = 0 := LinearMap.mem_ker.mp x.1.2
      simp [hτ, hσ, hx]
  refine Module.Projective.of_split i s (LinearMap.ext fun b => Subtype.ext ?_)
  have h1 : ((i b).1 : P) = -σ b.1 := rfl
  have h2 : (i b).2 = b.1 := rfl
  have h3 : ((s (i b) : LinearMap.ker ε') : P') = (i b).2 - τ ((i b).1 + σ (i b).2) := rfl
  change ((s (i b) : LinearMap.ker ε') : P') = b.1
  rw [h3, h1, h2]
  simp

/-- **The homological core, assembled.**  In the situation of `exists_retraction`, the kernel
of any surjection from a projective module onto `M` is projective. -/
theorem projective_ker
    [Module.Projective A C₁] [Module.Projective A C₀]
    [Module.Projective A D₁] [Module.Projective A D₀]
    (d₂ : C₂ →ₗ[A] C₁) (d₁ : C₁ →ₗ[A] C₀) (ε : C₀ →ₗ[A] M)
    (δ₁ : D₁ →ₗ[A] D₀) (ε' : D₀ →ₗ[A] M)
    (φ₁ : C₁ →ₗ[A] D₁) (φ₀ : C₀ →ₗ[A] D₀)
    (hd₂ : Function.Injective d₂)
    (hdd : ∀ u, d₁ (d₂ u) = 0)
    (hex₁ : ∀ v, d₁ v = 0 → ∃ u, d₂ u = v)
    (hεd : ∀ v, ε (d₁ v) = 0)
    (hex₀ : ∀ c, ε c = 0 → ∃ v, d₁ v = c)
    (hε : Function.Surjective ε)
    (hε'δ : ∀ w, ε' (δ₁ w) = 0)
    (hφε : ∀ c, ε' (φ₀ c) = ε c)
    (hφ₁ : ∀ v, δ₁ (φ₁ v) = φ₀ (d₁ v))
    (hφ₂ : ∀ u, φ₁ (d₂ u) = 0)
    {P : Type*} [AddCommGroup P] [Module A P] [Module.Projective A P]
    (η : P →ₗ[A] M) (hη : Function.Surjective η) :
    Module.Projective A (LinearMap.ker η) := by
  obtain ⟨h, hh⟩ := exists_retraction d₂ d₁ ε δ₁ ε' φ₁ φ₀ hd₂ hdd hex₁ hex₀ hε hε'δ hφε hφ₁ hφ₂
  exact projective_ker_of_projective_ker ε η hε hη
    (projective_ker_of_retraction d₂ d₁ ε h hh hdd hex₁ hex₀ hεd)

end Homological

/-! ## Reduction modulo `p` by diagram chasing -/

namespace ModP

variable {A₂ A₁ A₀ B₂ B₁ B₀ : Type*}
  [AddCommGroup A₂] [AddCommGroup A₁] [AddCommGroup A₀]
  [AddCommGroup B₂] [AddCommGroup B₁] [AddCommGroup B₀]

/-- Let `A₂ --d₂--> A₁ --d₁--> A₀` be a complex of abelian groups with `d₂` injective, exact at
`A₁`, and with `A₀` free of `p`-torsion.  Let `e₂ : B₂ → B₁` be its "reduction mod `p`": there
are maps `ρᵢ : Aᵢ → Bᵢ` commuting with the differentials, `ρ₂` surjective, `p B₂ = 0`, and
`ker ρ₁ ⊆ p A₁`.  Then `e₂` is injective. -/
theorem injective_of_exact (p : ℕ)
    (d₂ : A₂ →+ A₁) (d₁ : A₁ →+ A₀) (e₂ : B₂ →+ B₁) (ρ₂ : A₂ →+ B₂) (ρ₁ : A₁ →+ B₁)
    (hρ₂ : Function.Surjective ρ₂) (hB₂ : ∀ b : B₂, p • b = 0)
    (hρ₁ : ∀ a, ρ₁ a = 0 → ∃ a', a = p • a')
    (hcomm : ∀ a, ρ₁ (d₂ a) = e₂ (ρ₂ a))
    (hd₂ : Function.Injective d₂)
    (hdd : ∀ a, d₁ (d₂ a) = 0)
    (hex : ∀ a, d₁ a = 0 → ∃ a', d₂ a' = a)
    (htf : ∀ a : A₀, p • a = 0 → a = 0) :
    Function.Injective e₂ := by
  rw [injective_iff_map_eq_zero]
  intro b hb
  obtain ⟨u, rfl⟩ := hρ₂ b
  obtain ⟨v, hv⟩ := hρ₁ (d₂ u) (by rw [hcomm, hb])
  have hv0 : d₁ v = 0 := htf _ (by rw [← map_nsmul, ← hv, hdd])
  obtain ⟨u', rfl⟩ := hex v hv0
  have : u = p • u' := hd₂ (by rw [hv, map_nsmul])
  rw [this, map_nsmul, hB₂]

/-- Exactness at the middle term survives reduction mod `p`, provided the cokernel of `d₁` has
no `p`-torsion (`hsat`). -/
theorem exact_of_exact (p : ℕ)
    (d₂ : A₂ →+ A₁) (d₁ : A₁ →+ A₀) (e₂ : B₂ →+ B₁) (e₁ : B₁ →+ B₀)
    (ρ₂ : A₂ →+ B₂) (ρ₁ : A₁ →+ B₁) (ρ₀ : A₀ →+ B₀)
    (hρ₁ : Function.Surjective ρ₁) (hB₁ : ∀ b : B₁, p • b = 0)
    (hρ₀ : ∀ a, ρ₀ a = 0 → ∃ a', a = p • a')
    (hcomm₂ : ∀ a, ρ₁ (d₂ a) = e₂ (ρ₂ a))
    (hcomm₁ : ∀ a, ρ₀ (d₁ a) = e₁ (ρ₁ a))
    (hex : ∀ a, d₁ a = 0 → ∃ a', d₂ a' = a)
    (hsat : ∀ c v, d₁ v = p • c → ∃ v', d₁ v' = c) :
    ∀ b, e₁ b = 0 → ∃ c, e₂ c = b := by
  intro b hb
  obtain ⟨v, rfl⟩ := hρ₁ b
  obtain ⟨c, hc⟩ := hρ₀ (d₁ v) (by rw [hcomm₁, hb])
  obtain ⟨v', rfl⟩ := hsat c v hc
  obtain ⟨u, hu⟩ := hex (v - p • v') (by rw [map_sub, map_nsmul, hc, sub_self])
  refine ⟨ρ₂ u, ?_⟩
  rw [← hcomm₂, hu, map_sub, map_nsmul, hB₁, sub_zero]

end ModP

end Moldavanskii1163
