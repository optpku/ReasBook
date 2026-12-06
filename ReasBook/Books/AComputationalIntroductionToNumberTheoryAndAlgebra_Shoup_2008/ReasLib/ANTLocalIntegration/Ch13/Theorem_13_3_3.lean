/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch13.Definition_13_3_1
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.Module.Equiv.Basic

/-!
# The componentwise map into a product of modules (Theorem 13.3.3)

If `ρᵢ : M → Mᵢ'` (`i = 1, …, k`) are `R`-linear maps, the componentwise map
`α ↦ (ρ₁ α, …, ρ_k α)` is `R`-linear. The product `M₁' × ⋯ × M_k'` is the coordinate product
family `(i : ι) → M' i` (specialized at `ι = Fin k` for the source's finite product), and the
bundled owner is mathlib's `LinearMap.pi ρ : M →ₗ[R] ((i : ι) → M' i)`.

The same passage names the canonical notions *`R`-module isomorphism* (a bijective `R`-linear map,
`M ≃ₗ[R] M'`), the relation `M ≅ M'` (existence of such an isomorphism), and *`R`-module
automorphism* (`M ≃ₗ[R] M`, with group structure `LinearEquiv.automorphismGroup`). These are reused
directly in the check block below; the cross-reference to Theorems 6.22–6.26 is not formalized.
-/

public section

universe u v v' w

variable {R : Type u} {M : Type v} {ι : Type w} {M' : ι → Type v'}
  [Semiring R] [AddCommMonoid M] [Module R M]
  [∀ i, AddCommMonoid (M' i)] [∀ i, Module R (M' i)]

/-- Theorem 13.3.3. Given `R`-linear maps `ρᵢ : M → Mᵢ'`, the componentwise map
`α ↦ fun i ↦ ρ i α` into the product of the `Mᵢ'` is an `R`-linear map, stated through the
unbundled predicate `moduleHomDef`; the bundled form is `LinearMap.pi ρ`. -/
theorem moduleHomDef_piFamily (ρ : (i : ι) → M →ₗ[R] M' i) :
    @moduleHomDef R M ((i : ι) → M' i) _ _ _ _ _ (fun α i ↦ ρ i α) :=
  sorry

-- Canonical mathlib owners for Theorem 13.3.3: the bundled componentwise map and its API.
#check @LinearMap.pi
#check @LinearMap.pi_apply
#check @LinearMap.proj_pi

-- The binary coordinate product `((i : Fin 2) → M i)` is linearly equivalent to `M 0 × M 1`.
#check @LinearEquiv.piFinTwo

-- The source's "isomorphism" (`M ≅ M'` is `Nonempty (M ≃ₗ[R] M')`) and "automorphism" notions.
#check @LinearEquiv
#check @LinearEquiv.automorphismGroup

end
