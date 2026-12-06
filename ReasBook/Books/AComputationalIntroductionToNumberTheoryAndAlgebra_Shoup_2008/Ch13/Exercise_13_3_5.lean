/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Pi

/-!
# Exercise 13.3.5: the coordinate projection out of a product of modules is surjective linear

Shoup, Exercise 13.8 (section 13.3): for `R`-modules `M₁, …, M_k`, the coordinate projection
`π i : M₁ × ⋯ × M_k → M i`, which sends `(α₁, …, α_k)` to `α i`, is a surjective `R`-linear map.

In Lean the source's finite product `M₁ × ⋯ × M_k` is the family-indexed product `(i : ι) → φ i`
over an index type `ι` (with `ι := Fin k` recovering `M₁ × ⋯ × M_k`), and the projection is the
canonical bundled owner `LinearMap.proj i : ((i : ι) → φ i) →ₗ[R] φ i`. Its `R`-linearity is the
very type of the bundled map (there is no separate linearity obligation); its value rule
`(proj i) b = b i` is `LinearMap.proj_apply`, and its surjectivity is `LinearMap.proj_surjective`.
This module reuses those owners directly rather than redefining the projection.
-/

/- Exercise 13.3.5. For `R`-modules `φ i` indexed by `ι`, the coordinate projection
`π i = LinearMap.proj i : ((i : ι) → φ i) →ₗ[R] φ i`, which sends a tuple `(α₁, …, α_k)` to its
`i`-th coordinate (`(proj i) b = b i`), is a surjective `R`-linear map; `R`-linearity is carried by
the bundled type, and `ι := Fin k` recovers the source's finite product `M₁ × ⋯ × M_k`. -/
#check @LinearMap.proj_surjective

-- Companion canonical mathlib owners: the bundled projection `proj`, its value rule `proj_apply`
-- (the source's `(α₁, …, α_k) ↦ αᵢ`), and the binary-product specializations `fst`/`snd`.
#check @LinearMap.proj
#check @LinearMap.proj_apply
#check @LinearMap.fst
#check @LinearMap.snd
