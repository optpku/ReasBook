/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# Example 14.7.1: a basis of the row space and of the row null space

Shoup, §14.5 "Computing the image and kernel", Example 14.6 (the pipeline label is
`Example 14.7.1`). Continuing Shoup Examples 14.4 and 14.5, we take the concrete matrix

`A = !![0, 1, 1; 2, 1, 2; 2, 2, 0] : Matrix (Fin 3) (Fin 3) (ZMod 3)`,

whose reduced row echelon form is `B = !![1, 0, 2; 0, 1, 1; 0, 0, 0]` and whose row-operation matrix
is `X = !![1, 2, 0; 1, 0, 0; 2, 2, 1]`, satisfying `X * A = B`. The example reads off, from the
extended Gaussian elimination output, that

* the vectors `[1, 0, 2]` and `[0, 1, 1]` (the two nonzero rows of `B`) form a basis for the row
  space of `A`, the image of `λ_A = Matrix.vecMulLinear A`;
* the vector `[2, 2, 1]` (the last row of `X`, since `m - r = 1`) is a basis for the row null space
  of `A`, the kernel of `λ_A`.

The row space is the canonical `Submodule.span (ZMod 3) (Set.range A.row)`, which
`range_vecMulLinear` identifies with `(Matrix.vecMulLinear A).range = Im λ_A`; the row null space is
the canonical `LinearMap.ker A.vecMulLinear`. All data (the matrix, the two row-space basis
vectors, and the row-null-space basis vector) are given explicitly, and "is a basis" is spelled as
`LinearIndependent` together with the spanning equality, so the `_rowSpaceBasis` and
`_rowNullSpaceBasis` entries are `Prop`-valued and their bodies are pure proof debt (`:= sorry`).
-/

public section

open Matrix
open scoped Matrix

namespace Ch14

/-- The concrete `3 × 3` matrix `A` over `ZMod 3` of Shoup Example 14.4, used by Example 14.7.1:
`A = !![0, 1, 1; 2, 1, 2; 2, 2, 0]`. -/
def exampleMatrixA : Matrix (Fin 3) (Fin 3) (ZMod 3) :=
  !![0, 1, 1; 2, 1, 2; 2, 2, 0]

/-- The first listed basis vector of the row space, the row `[1, 0, 2]` of the reduced row echelon
form `B` of `exampleMatrixA`. -/
def exampleRowBasisVec₁ : Fin 3 → ZMod 3 :=
  ![1, 0, 2]

/-- The second listed basis vector of the row space, the row `[0, 1, 1]` of the reduced row echelon
form `B` of `exampleMatrixA`. -/
def exampleRowBasisVec₂ : Fin 3 → ZMod 3 :=
  ![0, 1, 1]

/-- The listed basis vector of the row null space, the vector `[2, 2, 1]` (the last row of the
row-operation matrix `X` of Example 14.5). -/
def exampleRowNullBasisVec : Fin 3 → ZMod 3 :=
  ![2, 2, 1]

/-- Example 14.7.1 (1): the vectors `[1, 0, 2]` and `[0, 1, 1]` form a basis for the row space of
`A`. Concretely, the indexed family `![exampleRowBasisVec₁, exampleRowBasisVec₂]` is linearly
independent over `ZMod 3` and spans `Submodule.span (ZMod 3) (Set.range exampleMatrixA.row)`, the
row space of `A`. -/
theorem example_rowSpaceBasis :
    LinearIndependent (ZMod 3) ![exampleRowBasisVec₁, exampleRowBasisVec₂] ∧
      Submodule.span (ZMod 3) (Set.range ![exampleRowBasisVec₁, exampleRowBasisVec₂]) =
        Submodule.span (ZMod 3) (Set.range exampleMatrixA.row) := sorry

/-- Example 14.7.1 (2): the vector `[2, 2, 1]` is a basis for the row null space of `A`.
Concretely, `exampleRowNullBasisVec` lies in the kernel of `λ_A = Matrix.vecMulLinear A` and spans
that kernel, i.e. `Submodule.span (ZMod 3) {exampleRowNullBasisVec} =
LinearMap.ker exampleMatrixA.vecMulLinear`. -/
theorem example_rowNullSpaceBasis :
    exampleRowNullBasisVec ∈ LinearMap.ker exampleMatrixA.vecMulLinear ∧
      Submodule.span (ZMod 3) {exampleRowNullBasisVec} =
        LinearMap.ker exampleMatrixA.vecMulLinear := sorry

/-- Companion to Example 14.7.1 (2): the listed vector `[2, 2, 1]` lies in the row null space of
`A`, i.e. `A *ᵥ [2, 2, 1] = 0`. This is the source's observation that `Rowᵢ(X) ∈ K` for `i > r`. -/
theorem example_rowNullSpace_mem : exampleRowNullBasisVec ᵥ* exampleMatrixA = 0 := sorry

/-- Companion to Example 14.7.1 (1): the two listed vectors `[1, 0, 2]` and `[0, 1, 1]` lie in the
row space of `A`, i.e. the span of the two listed vectors is contained in
`Submodule.span (ZMod 3) (Set.range exampleMatrixA.row)`. -/
theorem example_rowSpace_span_le :
    Submodule.span (ZMod 3) {exampleRowBasisVec₁, exampleRowBasisVec₂} ≤
      Submodule.span (ZMod 3) (Set.range exampleMatrixA.row) := sorry

/-- Bridge to the extended Gaussian elimination data of Example 14.5: the row-operation matrix
`X = !![1, 2, 0; 1, 0, 0; 2, 2, 1]` satisfies `X * A = B` with
`B = !![1, 0, 2; 0, 1, 1; 0, 0, 0]`, the input from which Example 14.7.1 reads off its bases. -/
theorem example_XA_eq_B :
    (!![1, 2, 0; 1, 0, 0; 2, 2, 1] : Matrix (Fin 3) (Fin 3) (ZMod 3)) * exampleMatrixA =
      !![1, 0, 2; 0, 1, 1; 0, 0, 0] := sorry

end Ch14

end
