/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Theorem_14_4_1

/-!
# `Mat_{S,T}` as a function on `Hom_R(M, N)` (Remark 14.4.9)

Shoup, §14.2 "Matrices and linear maps", remark following Theorem 14.4: `Hom_R(M, N)` is the
`R`-module of all `R`-linear maps `M → N` (Theorem 13.12), and `Mat_{S,T}` may be viewed as a
function from `Hom_R(M, N)` to matrices `R^{m×n}`, namely `ρ ↦ Mat_{S,T}(ρ)`.

In Lean, `Hom_R(M, N)` is the function space `M →ₗ[R] N` (with its module structure), and the
project's row-convention matrix function is `LinearMap.toMatrixRow` (Definition 14.4.4), whose
characteristic laws are proved there. This remark is thus canonical reuse: the labeled entry
below checks the function view and its defining laws rather than restating them.
-/

-- Remark 14.4.9. The function view of `Mat_{S,T}`: `Hom_R(M, N) = M →ₗ[R] N`,
-- `Mat_{S,T} : Hom_R(M, N) → Matrix ι κ R` is the row-convention matrix function
-- `LinearMap.toMatrixRow v₁ v₂`, with bases `v₁` of `M` (indexed by `ι`) and `v₂` of `N`
-- (indexed by `κ`).
#check @LinearMap.toMatrixRow

-- Remark 14.4.9, coordinate interpretation of `Mat_{S,T}` as a function on `Hom_R(M, N)`:
-- applying the matrix of `ρ` on the right to the coordinate vector `Vec_S α` yields the
-- coordinate vector `Vec_T (ρ α)`, i.e. Shoup eq. (14.2).
#check @LinearMap.toMatrixRow_mulVec_repr

-- Remark 14.4.9, uniqueness of the matrix produced by the function `Mat_{S,T}`.
#check @LinearMap.toMatrixRow_unique

-- Remark 14.4.9, owner bridge: the row-convention matrix `LinearMap.toMatrixRow` is the
-- transpose of mathlib's column-convention equivalence value `LinearMap.toMatrix`.
#check @LinearMap.toMatrixRow_def

#check @LinearMap.toMatrixRowEquiv
