/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch13.Definition_13_3_1

/-!
# Composition of `R`-module homomorphisms (Theorem 13.3.2)

Shoup, Theorem 13.3.2 (section 13.3): if `ρ : M → M'` and `ρ' : M' → M''` are `R`-linear maps, then
so is their composition `ρ' ∘ ρ : M → M''`.

The reusable bundled owner is mathlib's `LinearMap.comp`, `(ρ'.comp ρ : M →ₗ[R] M'')`, with value
lemma `LinearMap.comp_apply`. This file states the source's function-level closure on the
unbundled predicate `moduleHomDef` of Definition 13.3.1 as `moduleHomDef_comp`, and exposes the
bundled owner (`⇑(ρ' ∘ₗ ρ) = ρ' ∘ ρ`) as `linearMap_comp` together with the `#check` block below.
-/

public section

universe u v w w'

variable {R : Type u} {M : Type v} {M' : Type w} {M'' : Type w'}
  [Semiring R] [AddCommMonoid M] [AddCommMonoid M'] [AddCommMonoid M'']
  [Module R M] [Module R M'] [Module R M'']

/-- Theorem 13.3.2. If `ρ : M → M'` and `ρ' : M' → M''` are `R`-linear maps, then so is their
composition `ρ' ∘ ρ : M → M''`, i.e. `moduleHomDef (fun m ↦ ρ' (ρ m))`. -/
theorem moduleHomDef_comp (ρ : M → M') (ρ' : M' → M'')
    (hρ : @moduleHomDef.{u, v, w} R M M' _ _ _ _ _ ρ)
    (hρ' : @moduleHomDef.{u, w, w'} R M' M'' _ _ _ _ _ ρ') :
    @moduleHomDef.{u, v, w'} R M M'' _ _ _ _ _ fun m : M ↦ ρ' (ρ m) :=
  sorry

/-- The bundled form of Theorem 13.3.2: the composite `ρ' ∘ₗ ρ` is an `R`-linear map
`M →ₗ[R] M''` whose underlying function is the source's composition `ρ' ∘ ρ`. -/
theorem linearMap_comp (ρ : M →ₗ[R] M') (ρ' : M' →ₗ[R] M'') :
    ⇑(ρ' ∘ₗ ρ) = ρ' ∘ ρ :=
  sorry

end

-- Canonical mathlib owners for composition: the bundled `LinearMap.comp` with its value lemma.
#check @LinearMap.comp
#check @LinearMap.comp_apply
