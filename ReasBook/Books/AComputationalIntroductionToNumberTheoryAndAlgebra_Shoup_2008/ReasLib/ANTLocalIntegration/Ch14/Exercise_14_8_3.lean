/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Exercise_14_8_3_RREF

/-!
# Exercise 14.8.3: the reduced row echelon form is uniquely determined by `A`

Throughout §14.4, `F` denotes a field, `A` is an arbitrary `m × n` matrix over `F`, `X A = B` with
`X` an invertible `m × m` matrix, and `B` in reduced row echelon form (the property
`IsReducedRowEchelon` owned by `Ch14/Exercise_14_8_3_RREF.lean`).

The exercise shows that `B` is uniquely determined by `A`: if also `X' A = B'` with `X'` invertible
and `B'` in reduced row echelon form, then `B' = B`. The row equation `X A = B` is written with
matrix multiplication `*` on `Matrix (Fin m) (Fin n) F`, and invertibility is `IsUnit X`.
-/

public section

namespace Ch14

universe u

variable {F : Type u} [Field F] {m n : ℕ}

/-- Exercise 14.8.3: over a field `F`, if `X * A = B` and `X' * A = B'` where `X`, `X'` are
invertible `m × m` matrices and `B`, `B'` are `m × n` matrices in reduced row echelon form, then
`B' = B`. Equivalently, the reduced row echelon form `B` is uniquely determined by `A`. -/
theorem reduced_row_echelon_unique
    (X X' : Matrix (Fin m) (Fin m) F) (A B B' : Matrix (Fin m) (Fin n) F)
    (hX : IsUnit X) (hXA : X * A = B)
    (hX' : IsUnit X') (hXA' : X' * A = B')
    (hB : IsReducedRowEchelon B) (hB' : IsReducedRowEchelon B') :
    B' = B := sorry

end Ch14

end

-- Canonical anchors reused by the statement: matrix multiplication and the identity, the
-- invertibility predicate standing for "`X` is an invertible `m × m` matrix", and the RREF owner.
#check Matrix.mul_assoc
#check Matrix.one
#check IsUnit
#check Ch14.IsReducedRowEchelon
#check Ch14.isReducedRowEchelon_iff
