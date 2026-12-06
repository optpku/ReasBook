/-
Authors: Yankun Wang
-/

module

import Mathlib.Algebra.Module.Submodule.LinearMap

/-!
# `R`-module inclusion from a submodule (Example 13.3.1)

Shoup, Example (section 13.3): if `N` is a submodule of an `R`-module `M`, then the inclusion map
`i : N ⟶ M` is an `R`-linear map.

Mathlib already owns this map as the bundled linear map `Submodule.subtype N : N →ₗ[R] M`. This
item is pure canonical reuse: no new declaration is introduced. The labelled checks below identify
the owner and its value on an element.
-/

universe u v

variable {R : Type u} {M : Type v} [Semiring R] [AddCommMonoid M] [Module R M]

/- Example 13.3.1. For a submodule `N` of an `R`-module `M`, the inclusion map `N → M` is the
`R`-linear map `Submodule.subtype N : N →ₗ[R] M`, whose underlying function is the carrier
inclusion. -/
#check (Submodule.subtype : ∀ (N : Submodule R M), N →ₗ[R] M)

/- The underlying function of the inclusion linear map is the carrier inclusion. -/
#check (∀ (N : Submodule R M) (x : N), Submodule.subtype N x = Subtype.val x)
