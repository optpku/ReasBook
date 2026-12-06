/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.LinearAlgebra.Matrix.VecMulLinear

/-!
# Composition of the linear maps corresponding to matrices (Proposition 14.4.1)

Shoup, §14.2 "Matrices and linear maps": for a ring `R` and matrices `A : R^{m×n}`,
`B : R^{n×p}`, the corresponding linear maps `λ_A : R^{1×m} → R^{1×n}` (`v ↦ vA`) and
`λ_B : R^{1×n} → R^{1×p}` (`v ↦ vB`) satisfy `λ_B ∘ λ_A = λ_{AB}` (eq. (14.1)) — a one-line
consequence of associativity of matrix multiplication.

The canonical mathlib owner of `λ_A` is `Matrix.vecMulLinear`, and the composition law is
promoted to the shared owner `Matrix.vecMulLinear_mul` of
`ReasLib.LinearAlgebra.Matrix.VecMulLinear`. The labeled entry below is a thin typed bridge onto
that owner law.
-/

/- Proposition 14.4.1. If `A : R^{m×n}` and `B : R^{n×p}` and `λ_A`, `λ_B` are the corresponding
linear maps `R^{1×m} → R^{1×n}` (`v ↦ vA`) and `R^{1×n} → R^{1×p}` (`v ↦ vB`), then
`λ_B ∘ λ_A = λ_{AB}` (eq. (14.1)), i.e. the composite of `λ_A` and `λ_B` equals the linear map of
the product `A * B`. -/
#check (Matrix.vecMulLinear_mul :
  ∀ {m n p : Type} {R : Type} [Semiring R] [Fintype m] [Fintype n],
    (A : Matrix m n R) → (B : Matrix n p R) →
      Matrix.vecMulLinear (A * B) =
        (Matrix.vecMulLinear B).comp (Matrix.vecMulLinear A))
