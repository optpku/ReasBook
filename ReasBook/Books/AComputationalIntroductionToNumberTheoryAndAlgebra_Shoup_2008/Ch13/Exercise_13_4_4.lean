/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.LinearAlgebra.LinearIndependent.Span

/-!
# Exercise 13.4.4: images of a spanning family under a linear map

Shoup, **Exercise 13.4.4** (Chapter 13, §13.4 "Linear independence and bases"): suppose that
`{α_i}_{i = 1}^n` spans an `R`-module `M` and that `ρ : M ⟶ M'` is an `R`-linear map. Then
(a) `ρ` is surjective if and only if `{ρ(α_i)}_{i = 1}^n` spans `M'`, and (b) if
`{ρ(α_i)}_{i = 1}^n` is linearly independent then `ρ` is injective.

In Lean the source family `{α_i}_{i = 1}^n` is `v : ι → M` for an arbitrary index type `ι`
(no finiteness is used), its image family is `fun i ↦ ρ (v i)`, "spans `M`" is
`Submodule.span R (Set.range v) = ⊤`, surjectivity is `Function.Surjective ρ`, and injectivity is
`Function.Injective ρ`.

The reusable statements live in `ReasLib/LinearAlgebra/LinearIndependent/Span.lean`.
-/

public section

universe u v w x

namespace LinearMap

variable {R : Type u} {M : Type v} {M' : Type w} {ι : Type x}
variable [Ring R] [AddCommGroup M] [Module R M]
variable [AddCommGroup M'] [Module R M']

/- Exercise 13.4.4 (a): if `{α_i}_{i = 1}^n` spans `M`, then the `R`-linear map
`ρ : M ⟶ M'` is surjective if and only if the image family `{ρ(α_i)}_{i = 1}^n` spans `M'`. -/
#check (LinearMap.surjective_iff_span_range_comp :
  ∀ (ρ : M →ₗ[R] M') {v : ι → M}, Submodule.span R (Set.range v) = ⊤ →
    (Function.Surjective ρ ↔ Submodule.span R (Set.range (fun i ↦ ρ (v i))) = ⊤))

/- Exercise 13.4.4 (b): if `{α_i}_{i = 1}^n` spans `M` and the image family
`{ρ(α_i)}_{i = 1}^n` is linearly independent, then `ρ : M ⟶ M'` is injective. -/
#check (LinearMap.injective_of_linearIndependent_comp :
  ∀ (ρ : M →ₗ[R] M') {v : ι → M}, Submodule.span R (Set.range v) = ⊤ →
    LinearIndependent R (fun i ↦ ρ (v i)) → Function.Injective ρ)

end LinearMap

end
