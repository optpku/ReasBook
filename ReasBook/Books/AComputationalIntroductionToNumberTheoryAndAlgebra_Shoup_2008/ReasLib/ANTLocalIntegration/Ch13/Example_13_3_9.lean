/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs

/-!
# Example 13.3.9: a ring homomorphism fixing the base ring is linear

Shoup, Example 13.3.9: let `β` and `γ` be extension rings of `R`, viewed as `R`-modules
through the base inclusions (Example 13.1.5), i.e. with the `algebraMap R β`- and
`algebraMap R γ`-induced module structures. If the ring homomorphism `ρ : β →+* γ`
restricts to the identity on `R`, meaning `ρ (algebraMap R β c) = algebraMap R γ c`
for every `c : R`, then `ρ` is an `R`-linear map.

The bundled owner `ringHomToLinearMap` is the `R`-linear map `β →ₗ[R] γ` whose underlying
function is `ρ`; the labeled entry `example_13_3_9` restates the source's unbundled claim
`IsLinearMap R ⇑ρ` (Definition 13.3.1). The algebra-induced module structures are ambient,
so no instance switching is needed.
-/

@[expose] public section

universe u v w

variable {R : Type u} {β : Type v} {γ : Type w} [CommSemiring R] [CommSemiring β]
  [CommSemiring γ] [Algebra R β] [Algebra R γ]

/-- The ring homomorphism `ρ : β →+* γ` with `ρ (algebraMap R β c) = algebraMap R γ c` for all
`c : R`, viewed as an `R`-linear map `β →ₗ[R] γ` with underlying function `ρ`. -/
public def ringHomToLinearMap (ρ : β →+* γ)
    (hρ : ∀ c : R, ρ (algebraMap R β c) = algebraMap R γ c) : β →ₗ[R] γ :=
  { toFun := ⇑ρ
    map_add' := fun α δ ↦ ρ.map_add α δ
    map_smul' := fun c α ↦ by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, hρ]
      rfl }

/-- The bundled `R`-linear map `ringHomToLinearMap ρ hρ` acts on `α : β` by `ρ α`. -/
public theorem ringHomToLinearMap_apply (ρ : β →+* γ)
    (hρ : ∀ c : R, ρ (algebraMap R β c) = algebraMap R γ c) (α : β) :
    ringHomToLinearMap ρ hρ α = ρ α :=
  sorry

/-- The map `ringHomToLinearMap ρ hρ` is additive on the extension rings:
`ρ (α + δ) = ρ α + ρ δ`. -/
public theorem ringHomToLinearMap_map_add (ρ : β →+* γ)
    (hρ : ∀ c : R, ρ (algebraMap R β c) = algebraMap R γ c) (α δ : β) :
    ringHomToLinearMap ρ hρ (α + δ) = ringHomToLinearMap ρ hρ α + ringHomToLinearMap ρ hρ δ :=
  sorry

/-- The map underlying `ringHomToLinearMap ρ hρ` is `R`-linear:
`ρ (c • α) = c • ρ α`, where `c • α = algebraMap R β c * α` and
`c • ρ α = algebraMap R γ c * ρ α`. -/
public theorem ringHomToLinearMap_map_smul (ρ : β →+* γ)
    (hρ : ∀ c : R, ρ (algebraMap R β c) = algebraMap R γ c) (c : R) (α : β) :
    ringHomToLinearMap ρ hρ (c • α) = c • ringHomToLinearMap ρ hρ α :=
  sorry

/-- The source's displayed scalar computation: for every `c : R` and `α : β`,
`ρ (algebraMap R β c * α) = ρ (algebraMap R β c) * ρ α = algebraMap R γ c * ρ α`. -/
public theorem ringHomToLinearMap_mul_smul (ρ : β →+* γ)
    (hρ : ∀ c : R, ρ (algebraMap R β c) = algebraMap R γ c) (c : R) (α : β) :
    ρ (algebraMap R β c * α) = algebraMap R γ c * ρ α :=
  sorry

/-- Example 13.3.9. Let `β` and `γ` be extension rings of `R`, viewed as `R`-modules through
their base inclusions. If the ring homomorphism `ρ : β →+* γ` restricts to the identity on `R`,
i.e. `ρ (algebraMap R β c) = algebraMap R γ c` for all `c : R`, then `ρ` is an `R`-linear map:
for all `α δ : β` and `c : R`,
`ρ (α + δ) = ρ α + ρ δ` and `ρ (c • α) = ρ (algebraMap R β c * α)
= ρ (algebraMap R β c) ρ α = c • ρ α`. -/
public theorem example_13_3_9 (ρ : β →+* γ)
    (hρ : ∀ c : R, ρ (algebraMap R β c) = algebraMap R γ c) : IsLinearMap R ρ :=
  sorry
