/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Definition_14_4_1

/-!
# The map `Λ : R^{m×n} → Hom_R(R^{1×m}, R^{1×n})` (Example 14.4.1)

Shoup, Example 14.4.1: with `M = R^{1×m}`, `N = R^{1×n}` and the standard bases, the map
`Λ : A ↦ λ_A` sending a matrix to the corresponding row-vector linear map is an `R`-module
isomorphism.

Row vectors `R^{1×m}` are represented by the function space `m → R`, and `λ_A` is the project
owner `Matrix.vecMulLinearMap A = Matrix.vecMulLinear A`. The owner below bundles `A ↦ λ_A` as
the `R`-linear map `Matrix.Lambda`, which is linear over `R` itself; mathlib's
`Matrix.toLinearMapRight'` records the same function as a *semilinear* equivalence over `Rᵐᵒᵖ`
and is bridged below rather than used as the `R`-linear owner.
-/

public section

open Matrix

universe u

namespace Matrix

variable {m n p : Type u} {R : Type u} [CommSemiring R]

/-- Additivity of the underlying function of `Matrix.Lambda`, on the concrete row action. -/
theorem Lambda_map_add [Fintype m] :
    ∀ A B : Matrix m n R, (A + B).vecMulLinear = A.vecMulLinear + B.vecMulLinear :=
  sorry

/-- Scalar compatibility of the underlying function of `Matrix.Lambda`, on the concrete row
action. -/
theorem Lambda_map_smul [Fintype m] (r : R) (A : Matrix m n R) :
    (r • A).vecMulLinear = r • A.vecMulLinear :=
  sorry

/-- The `R`-linear map `Λ` sending a matrix `A : R^{m×n}` to the linear map
`λ_A : R^{1×m} → R^{1×n}`, `v ↦ vA`, of Definition 14.4.1. It is built from the concrete row
action `Matrix.vecMulLinear`; the source-labeled statement is in `Ch14.Example_14_4_1`. -/
noncomputable def Lambda [Fintype m] : Matrix m n R →ₗ[R] ((m → R) →ₗ[R] n → R) where
  toFun A := A.vecMulLinear
  map_add' := Lambda_map_add
  map_smul' := Lambda_map_smul

/-- Companion value rule for `Matrix.Lambda`: on a matrix `A`, `Λ A` is exactly `λ_A`, so that
`(Λ A) v = v ᵥ* A` for every row vector `v`. -/
theorem Lambda_apply [Fintype m] (A : Matrix m n R) (v : m → R) :
    Lambda (R := R) A v = v ᵥ* A :=
  sorry

/-- Companion coherence lemma: `Λ A` is the row-convention linear map `Matrix.vecMulLinearMap A`
of Definition 14.4.1. -/
theorem Lambda_eq_vecMulLinearMap [Fintype m] (A : Matrix m n R) :
    Lambda (R := R) A = vecMulLinearMap A :=
  sorry

/-- Companion multiplicative law for `Matrix.Lambda`: `Λ (A * B) = Λ B ∘ₗ Λ A`, the row-vector
instance of Shoup eq. (14.1). -/
theorem Lambda_mul [Fintype m] [Fintype n] (A : Matrix m n R) (B : Matrix n p R) :
    Lambda (R := R) (A * B) = (Lambda (R := R) B).comp (Lambda (R := R) A) :=
  sorry

/-- Companion bridge to mathlib: the `R`-linear owner `Matrix.Lambda` and the semilinear
row-action equivalence `Matrix.toLinearMapRight'` have the same underlying function. Note that
`Matrix.toLinearMapRight'` is semilinear over `Rᵐᵒᵖ`, so this compares the underlying functions
(as terms of the same codomain) rather than the two bundled linear maps. -/
theorem Lambda_toLinearMapRight' [Fintype m] [DecidableEq m] (A : Matrix m n R) :
    (Lambda (R := R) A : (m → R) →ₗ[R] n → R) =
      Matrix.toLinearMapRight' A :=
  sorry

/-- Companion injectivity law for `Matrix.Lambda`: the map `A ↦ λ_A` is injective, so distinct
matrices give distinct linear maps. -/
theorem Lambda_injective [Fintype m] :
    Function.Injective (Lambda (R := R) : Matrix m n R → ((m → R) →ₗ[R] n → R)) :=
  sorry

/-- Bijectivity companion for the core owner `Matrix.Lambda`: the map
`Λ : R^{m×n} → Hom_R(R^{1×m}, R^{1×n})` is bijective; since `Λ` is a bundled `R`-linear map, this
makes it an `R`-module isomorphism. The labeled source entry lives in `Ch14.Example_14_4_1`. -/
theorem Lambda_bijective [Fintype m] :
    Function.Bijective (Lambda (R := R) : Matrix m n R → ((m → R) →ₗ[R] n → R)) :=
  sorry

end Matrix

end
