/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Algebra.Module.SubmoduleSum

/-!
# Example 13.3.7: the summation map `M₁ × ⋯ × M_k → M`

Shoup, Example 13.3.7 (section 13.3): if `M₁, …, M_k` are submodules of an `R`-module `M`, then
the map

  `ρ : M₁ × ⋯ × M_k → M,   (α₁, …, α_k) ↦ α₁ + ⋯ + α_k`

is `R`-linear and its image is the submodule `M₁ + ⋯ + M_k`.

In Lean the source's `k`-fold product and sum are the family-indexed forms `(∀ i, A i)` and
`⨆ i, A i` for a finite index type `ι`; specializing `ι := Fin k` recovers the literal
`M₁ × ⋯ × M_k` and `M₁ + ⋯ + M_k`. The reusable mathematics is owned by
`ReasLib.Algebra.Module.SubmoduleSum`, which defines the bundled map `LinearMap.piSum`, its value
rule `LinearMap.piSum_apply`, the image description `LinearMap.range_piSum`, the single-coordinate
evaluation `LinearMap.piSum_apply_single`, and the reindexing bridge
`LinearMap.range_piSum_comp_equiv`. This file keeps the labelled source-facing entry as a check
against that owner.
-/

universe u v w

/- Example 13.3.7: for a finite family of submodules `A : ι → Submodule R M` of an `R`-module `M`,
the summation map `ρ : (∀ i, A i) →ₗ[R] M`, `c ↦ ∑ i, (c i : M)`, is `R`-linear (`LinearMap.piSum`)
and its range is the submodule `⨆ i, A i`. -/
#check (LinearMap.range_piSum :
  ∀ {R : Type u} {ι : Type v} {M : Type w} [Semiring R] [AddCommMonoid M] [Module R M]
    (A : ι → Submodule R M) [Fintype ι], LinearMap.range (LinearMap.piSum A) = ⨆ i, A i)

#check (LinearMap.piSum :
  ∀ {R : Type u} {ι : Type v} {M : Type w} [Semiring R] [AddCommMonoid M] [Module R M]
    (A : ι → Submodule R M) [Fintype ι], (∀ i, A i) →ₗ[R] M)
