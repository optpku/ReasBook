/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# The total transformation of a Gaussian elimination run is invertible (Proposition 14.6.1)

Shoup, §14.4 "Gaussian elimination" (p. 391, after Fig. 14.1). Suppose the Gaussian elimination
algorithm on a matrix `A ∈ F^{m×n}` performs a total of `t` elementary row operations and produces
the final matrix `B`. The `e`-th elementary row operation, for `e = 1, …, t`, amounts to
multiplying the current value of `B` on the left by a particular invertible `m × m` matrix `X_e`.
So the final output satisfies `B = X A`, where `X = X_t X_{t-1} ⋯ X_1`. Since the product of
invertible matrices is invertible, `X` is itself invertible.

The formal owner of "an invertible `m × m` matrix" is mathlib's `GL (Fin m) F`. A run is recorded
as the list `Xs = [X_1, …, X_t]` of its row-operation matrices in application order, so the total
transformation `X = X_t ⋯ X_1` is the accumulated product `Matrix.gaussianElimX Xs`, an explicit
element of `GL (Fin m) F` (hence invertible by construction). The source's `B = X A` is the matrix
identity `B = (gaussianElimX Xs : Matrix (Fin m) (Fin m) F) * A`; the "product of invertibles is
invertible" clause is the fact that this total transformation is a unit after coercion
(`IsUnit (gaussianElimX Xs : Matrix (Fin m) (Fin m) F)`).
-/

public section

open Matrix

universe u

namespace Matrix

variable {F : Type u} [Field F]

/-- The total transformation `X = X_t X_{t-1} ⋯ X_1` of a Gaussian elimination run, given the
list `Xs = [X_1, …, X_t]` of its elementary row-operation matrices in application order. This is
the accumulated product of the reversed list, an element of the general linear group `GL (Fin m) F`
and hence an invertible `m × m` matrix. -/
noncomputable abbrev gaussianElimX {m : ℕ} (Xs : List (GL (Fin m) F)) : GL (Fin m) F :=
  Xs.reverse.prod

/-- The defining equation of `gaussianElimX`, after coercing to matrices: the total transformation
is the reversed product `X_t ⋯ X_1` of the run's row-operation matrices. -/
theorem gaussianElimX_def {m : ℕ} (Xs : List (GL (Fin m) F)) :
    (gaussianElimX Xs : Matrix (Fin m) (Fin m) F) =
      (Xs.reverse.map fun X ↦ (X : Matrix (Fin m) (Fin m) F)).prod := sorry

/-- Row-action clause of the §14.4 Gaussian elimination setup: if a run given in the raw matrix
form `B = (Xs.reverse.map (↑·)).prod * A` produces `B` from `A`, then the very same row-action
identity holds for the accumulated transformation `X = X_t ⋯ X_1`, namely
`B = (gaussianElimX Xs : Matrix (Fin m) (Fin m) F) * A`. -/
theorem gaussianElimX_mul_A {m n : ℕ} (Xs : List (GL (Fin m) F))
    (A B : Matrix (Fin m) (Fin n) F)
    (hB : B = (Xs.reverse.map fun X ↦ (X : Matrix (Fin m) (Fin m) F)).prod * A) :
    B = (gaussianElimX Xs : Matrix (Fin m) (Fin m) F) * A := sorry

/-- Invertibility clause of the §14.4 Gaussian elimination setup. The total transformation
`X = X_t ⋯ X_1` of a Gaussian elimination run is itself invertible: a product of invertible
matrices is invertible, so `IsUnit (gaussianElimX Xs : Matrix (Fin m) (Fin m) F)`. -/
theorem isUnit_gaussianElimX {m : ℕ} (Xs : List (GL (Fin m) F)) :
    IsUnit (gaussianElimX Xs : Matrix (Fin m) (Fin m) F) := sorry

/-- Accumulation law for `gaussianElimX`. Appending one more elementary row operation `X` to the
run multiplies the total transformation on the left by `X`: after coercing to matrices,
`gaussianElimX (Xs ++ [X]) = X * gaussianElimX Xs`. This exposes the run's recursive structure
used to build `X = X_t ⋯ X_1` operation-by-operation. -/
theorem gaussianElimX_append {m : ℕ} (Xs : List (GL (Fin m) F)) (X : GL (Fin m) F) :
    (gaussianElimX (Xs ++ [X]) : Matrix (Fin m) (Fin m) F) =
      (X : Matrix (Fin m) (Fin m) F) * (gaussianElimX Xs : Matrix (Fin m) (Fin m) F) := sorry

/-- Proposition 14.6.1. Suppose the Gaussian elimination algorithm on `A` performs a total of `t`
elementary row operations, recorded as the list `Xs = [X_1, …, X_t]` of invertible `m × m`
matrices, and produces the final matrix `B`. Then the final output value of `B` satisfies
`B = X A` where `X = X_t X_{t-1} ⋯ X_1`, and since the product of invertible matrices is
invertible, `X` itself is invertible. Both clauses are stated for the explicit total
transformation `X = gaussianElimX Xs`. -/
theorem gaussianElimX_total {m n : ℕ} (Xs : List (GL (Fin m) F))
    (A B : Matrix (Fin m) (Fin n) F)
    (hB : B = (Xs.reverse.map fun X ↦ (X : Matrix (Fin m) (Fin m) F)).prod * A) :
    B = (gaussianElimX Xs : Matrix (Fin m) (Fin m) F) * A ∧
      IsUnit (gaussianElimX Xs : Matrix (Fin m) (Fin m) F) := sorry

end Matrix

end

-- Canonical anchors reused by this item: the general linear group of invertible `m × m` matrices,
-- its coercion laws to matrices, and the unit (invertibility) interface.
#check @Matrix.GeneralLinearGroup
#check @Matrix.GeneralLinearGroup.coe_mul
#check @Matrix.GeneralLinearGroup.coe_one
#check @Matrix.GeneralLinearGroup.coe_inv
#check @Units.val_mul
#check @isUnit_iff_exists
#check @IsUnit.unit_spec
#check @List.prod_append
