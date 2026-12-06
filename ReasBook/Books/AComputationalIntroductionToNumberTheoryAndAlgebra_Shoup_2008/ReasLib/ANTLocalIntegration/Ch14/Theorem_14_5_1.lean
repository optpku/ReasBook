/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Definition_14_4_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Definition_14_5_1
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch14.Definition_14_5_1

/-!
# Theorem 14.5.1: invertibility versus bijectivity of `λ_A`

Shoup, §14.3 "The inverse of a matrix", Theorem 14.5 (pipeline label Theorem 14.5.1). For
`A ∈ R^{n×n}` over a commutative ring `R`, with `λ_A : R^{1×n} → R^{1×n}` the corresponding
`R`-linear row map `v ↦ vA`, the matrix `A` is invertible if and only if `λ_A` is bijective, in
which case `λ_{A⁻¹} = λ_A⁻¹`.

Invertibility is the source predicate `Ch14.IsInvertibleMatrix` of Definition 14.5.1, and the
inverse matrix in part (2) is an explicitly quantified `B` with `Ch14.IsMatrixInverse B A`. The
row map is the owner `Matrix.vecMulLinearMap` of Definition 14.4.1, and the inverse linear map
`λ_A⁻¹` is the canonical `LinearEquiv.ofBijective`.
-/

public section

universe u

namespace Ch14

variable {R : Type u} {n : Type u} [CommRing R] [Fintype n]

section

variable [DecidableEq n]

/-- Theorem 14.5.1 (1). A square matrix `A : Matrix n n R` is invertible, i.e.
`IsInvertibleMatrix A`, if and only if the corresponding `R`-linear row map
`λ_A = Matrix.vecMulLinearMap A` on `R^{1×n}`, `v ↦ vA`, is bijective. -/
theorem vecMulLinearMap_bijective_iff_isInvertibleMatrix (A : Matrix n n R) :
    IsInvertibleMatrix A ↔ Function.Bijective (Matrix.vecMulLinearMap A) :=
  by
    change (∃ B : Matrix n n R, B * A = 1 ∧ A * B = 1) ↔ _
    constructor
    · rintro ⟨B, hBA, hAB⟩
      exact (Matrix.toLinearEquivRight'OfInv hBA hAB).bijective
    · intro h
      let e := LinearEquiv.ofBijective (Matrix.vecMulLinearMap A) h
      let B := LinearMap.toMatrixRight' (e.symm : (n → R) →ₗ[R] n → R)
      have hB : B.toLinearMapRight' = (e.symm : (n → R) →ₗ[R] n → R) :=
        LinearEquiv.symm_apply_apply _ _
      refine ⟨B, ?_, ?_⟩
      · apply Matrix.toLinearMapRight'.injective
        rw [Matrix.toLinearMapRight'_mul, Matrix.toLinearMapRight'_one, hB]
        apply LinearMap.ext
        exact e.apply_symm_apply
      · apply Matrix.toLinearMapRight'.injective
        rw [Matrix.toLinearMapRight'_mul, Matrix.toLinearMapRight'_one, hB]
        apply LinearMap.ext
        exact e.symm_apply_apply

/-- Companion to Theorem 14.5.1 (1), forward direction: an invertible matrix `A` yields a
bijective row map `λ_A = Matrix.vecMulLinearMap A`. -/
theorem vecMulLinearMap_bijective_of_isInvertibleMatrix (A : Matrix n n R)
    (hA : IsInvertibleMatrix A) :
    Function.Bijective (Matrix.vecMulLinearMap A) :=
  by
    exact (vecMulLinearMap_bijective_iff_isInvertibleMatrix A).1 hA

/-- Companion to Theorem 14.5.1 (1), reverse direction: a matrix whose row map
`λ_A = Matrix.vecMulLinearMap A` is bijective is invertible. -/
theorem isInvertibleMatrix_of_vecMulLinearMap_bijective (A : Matrix n n R)
    (h : Function.Bijective (Matrix.vecMulLinearMap A)) :
    IsInvertibleMatrix A :=
  by
    exact (vecMulLinearMap_bijective_iff_isInvertibleMatrix A).2 h

/-- Theorem 14.5.1 (2). If `B` is an inverse of `A`, i.e. `IsMatrixInverse B A`, then the row map
`λ_B = Matrix.vecMulLinearMap B` is the inverse linear map `λ_A⁻¹` of
`λ_A = Matrix.vecMulLinearMap A`, namely the inverse of the linear equivalence
`LinearEquiv.ofBijective (Matrix.vecMulLinearMap A) h`. -/
theorem vecMulLinearMap_inverse (A B : Matrix n n R) (hB : IsMatrixInverse B A)
    (h : Function.Bijective (Matrix.vecMulLinearMap A)) :
    Matrix.vecMulLinearMap B =
      ((LinearEquiv.ofBijective (Matrix.vecMulLinearMap A) h).symm :
          (n → R) →ₗ[R] n → R) :=
  by
    change B * A = 1 ∧ A * B = 1 at hB
    let e := LinearEquiv.ofBijective (Matrix.vecMulLinearMap A) h
    apply LinearMap.ext
    intro x
    apply e.injective
    change A.toLinearMapRight' (B.toLinearMapRight' x) = e (e.symm x)
    rw [← Matrix.toLinearMapRight'_mul_apply, hB.1, Matrix.toLinearMapRight'_one]
    exact (e.apply_symm_apply x).symm

/-- Theorem 14.5.1 (2), chosen-inverse form: for a matrix with `Invertible A` data, the row map
`λ_{⅟A}` of the chosen inverse `⅟A` is the inverse `λ_A⁻¹` of `λ_A`. -/
theorem vecMulLinearMap_invOf (A : Matrix n n R) [Invertible A]
    (h : Function.Bijective (Matrix.vecMulLinearMap A)) :
    Matrix.vecMulLinearMap (⅟A) =
      ((LinearEquiv.ofBijective (Matrix.vecMulLinearMap A) h).symm :
          (n → R) →ₗ[R] n → R) :=
  by
    apply vecMulLinearMap_inverse A (⅟A) _ h
    exact ⟨invOf_mul_self A, mul_invOf_self A⟩

end

/-- The bundled linear equivalence with underlying map `λ_A = Matrix.vecMulLinearMap A`, built from
a bijectivity proof `h` via `LinearEquiv.ofBijective`. -/
noncomputable def vecMulLinearLinearEquiv (A : Matrix n n R)
    (h : Function.Bijective (Matrix.vecMulLinearMap A)) :
    (n → R) ≃ₗ[R] n → R :=
  LinearEquiv.ofBijective (Matrix.vecMulLinearMap A) h

/-- Value rule for `vecMulLinearLinearEquiv`: its underlying map is `λ_A`, i.e.
`vecMulLinearLinearEquiv A h v = Matrix.vecMulLinearMap A v`. -/
theorem vecMulLinearLinearEquiv_apply (A : Matrix n n R)
    (h : Function.Bijective (Matrix.vecMulLinearMap A)) (v : n → R) :
    vecMulLinearLinearEquiv A h v = Matrix.vecMulLinearMap A v :=
  by rfl

end Ch14

end
