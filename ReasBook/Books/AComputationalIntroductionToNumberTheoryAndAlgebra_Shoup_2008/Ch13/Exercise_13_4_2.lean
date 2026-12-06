/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.LinearAlgebra.LinearIndependent.Map

/-!
# Exercise 13.4.2: a linear map preserves linear dependence

Shoup, **Exercise 13.4.2**, Chapter 13, §13.4 "Linear independence and bases": if
`ρ : M ⟶ M'` is an `R`-linear map and `{α_i}_{i = 1}^n` is a linearly dependent family of
elements of an `R`-module `M`, then `{ρ(α_i)}_{i = 1}^n` is a linearly dependent family of
elements of `M'`.

In Lean the source family is `v : ι → M` over an index type `ι`, its image is
`fun i ↦ ρ (v i)`, and "linearly dependent" is `¬ LinearIndependent R v`. No injectivity
hypothesis is required: the statement is the contrapositive of `LinearIndependent.of_comp`.
-/

public section

universe u v w x

namespace LinearIndependent

/- Exercise 13.4.2 (Shoup, §13.4): if `ρ : M ⟶ M'` is an `R`-linear map and `{α_i}_{i = 1}^n` is
a linearly dependent family of elements of an `R`-module `M`, then the image family
`{ρ(α_i)}_{i = 1}^n` is also linearly dependent. In Lean the source family is `v : ι → M`, its
image is `fun i ↦ ρ (v i)`, and linear dependence is `¬ LinearIndependent R v`. No injectivity of
`ρ` is assumed. -/
#check (LinearIndependent.not_linearIndependent_map :
  ∀ {R : Type u} {M : Type v} {M' : Type w} {ι : Type x}
    [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    (ρ : M →ₗ[R] M') {v : ι → M},
    ¬ LinearIndependent R v → ¬ LinearIndependent R fun i ↦ ρ (v i))

end LinearIndependent
