/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Example_14_4_1_Lambda
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Definition_14_4_4
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Theorem_14_4_1
public import Mathlib.LinearAlgebra.StdBasis

/-!
# Example 14.4.1: `Λ` is the inverse of `Mat_{S,T}` for the standard bases

Shoup, Example 14.4.1: take `M = R^{1×m}` and `N = R^{1×n}` with their standard bases `S` and
`T`. Then the coordinate maps `Vec_S` and `Vec_T` are the identity maps, and the previous
theorem says that the map `Λ : A ↦ λ_A` from `R^{m×n}` to `Hom_R(R^{1×m}, R^{1×n})` is the
inverse of `Mat_{S,T}`, hence an `R`-module isomorphism.

Row vectors `R^{1×m}` and `R^{1×n}` are represented by `m → R` and `n → R`, with matrix
`A : Matrix m n R`; the standard bases are `Pi.basisFun R m` and `Pi.basisFun R n`, whose
coordinate maps are `LinearEquiv.refl`, so the general preimage
`Vec_T⁻¹ ∘ λ_A ∘ Vec_S` collapses to `λ_A`. The owner `Matrix.Lambda` lives in
`Ch14/Example_14_4_1_Lambda.lean`; the `Mat_{S,T}` maps are the project owners
`LinearMap.toMatrixRow` and `LinearMap.toMatrixRowPreimage`.
-/

public section

open Matrix Module

universe u

namespace Matrix

/-- The coordinate map `Vec_S` of the standard basis `S = Pi.basisFun R η` of `R^{1×η}` is the
identity map (mathlib's `Pi.basisFun_equivFun`); used for both `S` and `T` below. -/
theorem stdCoord_repr_refl (R : Type u) [Semiring R] {η : Type u} [Fintype η] :
    (Pi.basisFun R η).equivFun = (LinearEquiv.refl R (η → R)) :=
  sorry

variable {m n : Type u} {R : Type u} [CommSemiring R] [Fintype m] [Fintype n] [DecidableEq m]

/-- The `R`-module equivalence `Λ : R^{m×n} ≃ₗ[R] Hom_R(R^{1×m}, R^{1×n})`,
`A ↦ λ_A`, at the standard bases, bundled from the injective owner `Matrix.Lambda`. Its inverse is
`Mat_{S,T} = LinearMap.toMatrixRow` at the standard bases. -/
noncomputable def LambdaEquiv :
    Matrix m n R ≃ₗ[R] ((m → R) →ₗ[R] n → R) :=
  LinearEquiv.ofBijective Matrix.Lambda Matrix.Lambda_bijective

/-- Example 14.4.1 (2). At the standard bases, the standard-basis form of Theorem 14.4.1 (2): the
inverse `Vec_T⁻¹ ∘ λ_A ∘ Vec_S` of a matrix `A` is the linear map `λ_A = Λ A` associated with
`A`, i.e. `Λ` is the preimage map of `Mat_{S,T}`. -/
theorem Lambda_eq_stdPreimage (A : Matrix m n R) :
    Matrix.Lambda A =
      LinearMap.toMatrixRowPreimage (Pi.basisFun R m) (Pi.basisFun R n) A :=
  sorry

/-- Example 14.4.1 (3). At the standard bases, `Λ (Mat_{S,T} f) = f` for every `R`-linear map
`f : R^{1×m} → R^{1×n}`: the composition `Λ ∘ Mat_{S,T}` is the identity. -/
theorem Lambda_toMatrixRow_std (f : (m → R) →ₗ[R] n → R) :
    Matrix.Lambda (LinearMap.toMatrixRow (Pi.basisFun R m) (Pi.basisFun R n) f) = f :=
  sorry

/-- Example 14.4.1 (4). At the standard bases, `Mat_{S,T}(λ_A) = A` for every matrix `A`: the
composition `Mat_{S,T} ∘ Λ` is the identity. -/
theorem toMatrixRow_stdLambda (A : Matrix m n R) :
    LinearMap.toMatrixRow (Pi.basisFun R m) (Pi.basisFun R n) (Matrix.Lambda A) = A :=
  sorry

/-- Companion value rule for `Matrix.LambdaEquiv`: on a matrix `A`, `Λ A` is `λ_A = Matrix.Lambda A`. -/
theorem LambdaEquiv_apply (A : Matrix m n R) :
    LambdaEquiv A = Matrix.Lambda A :=
  sorry

/-- Companion inverse law for the `R`-module isomorphism `Matrix.LambdaEquiv`: at the standard
bases it inverts `Mat_{S,T}`, i.e. `LinearMap.toMatrixRow (Pi.basisFun R m) (Pi.basisFun R n)`. -/
theorem LambdaEquiv_symm_apply (f : (m → R) →ₗ[R] n → R) :
    LambdaEquiv.symm f = LinearMap.toMatrixRow (Pi.basisFun R m) (Pi.basisFun R n) f :=
  sorry

/-- Example 14.4.1 (1), inverse map form. At the standard bases `S = Pi.basisFun R m` of
`R^{1×m}` and `T = Pi.basisFun R n` of `R^{1×n}`, the map `Λ : A ↦ λ_A` from `R^{m×n}` to
`Hom_R(R^{1×m}, R^{1×n})` is the inverse of `Mat_{S,T}`: the inverse of the `R`-module
isomorphism `Matrix.LambdaEquiv` is the row-convention matrix map `LinearMap.toMatrixRow`. -/
theorem lambda_isRModuleIso (f : (m → R) →ₗ[R] n → R) :
    LambdaEquiv.symm f = LinearMap.toMatrixRow (Pi.basisFun R m) (Pi.basisFun R n) f :=
  LambdaEquiv_symm_apply f
end Matrix

-- Canonical anchors: the standard basis, the row-action owner `λ_A`, and mathlib's semilinear
-- row equivalence `Matrix.toLinearMapRight'` with its row-convention inverse
-- `LinearMap.toMatrixRight'`.
#check @Pi.basisFun
#check @Matrix.vecMulLinear
#check @Matrix.toLinearMapRight'
#check @LinearMap.toMatrixRight'
#check @LinearMap.toMatrixRow
#check @LinearMap.toMatrixRowPreimage

end
