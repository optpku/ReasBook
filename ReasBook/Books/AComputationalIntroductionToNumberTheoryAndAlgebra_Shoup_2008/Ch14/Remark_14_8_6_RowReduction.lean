/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Exercise_14_8_3_RREF

/-!
# Remark 14.8.6: the standing row-reduction setup

Throughout the setup fixed before the exercises following Remark 14.8.6, `F` is a field, `A` is an
arbitrary `m × n` matrix over `F`, `X` is an invertible `m × m` matrix, and `B` is an `m × n`
matrix in reduced row echelon form with `X * A = B`.

This module owns the bundled record `RowReductionSetup` collecting exactly that data and those
hypotheses, so downstream exercises can take one explicit parameter instead of restating the
standing assumptions. The reduced row echelon form predicate is the existing
`Ch14.IsReducedRowEchelon`; invertibility of `X` is `IsUnit X`, the matrix surface used
throughout the chapter.
-/

public section

namespace Ch14

universe u

/-- The standing setup of Remark 14.8.6: a field `F`, natural dimensions `m`, `n`, an arbitrary
`m × n` matrix `A`, an invertible `m × m` matrix `X`, and an `m × n` matrix `B` in reduced row
echelon form with `X * A = B`. -/
structure RowReductionSetup (F : Type u) [Field F] (m n : ℕ) where
  /-- The arbitrary `m × n` matrix `A`. -/
  A : Matrix (Fin m) (Fin n) F
  /-- The invertible `m × m` row-operation matrix `X`. -/
  X : Matrix (Fin m) (Fin m) F
  /-- The `m × n` matrix `B` in reduced row echelon form. -/
  B : Matrix (Fin m) (Fin n) F
  /-- `X` is invertible. -/
  isUnit_X : IsUnit X
  /-- The row equation `X * A = B`. -/
  mul_eq : X * A = B
  /-- `B` is in reduced row echelon form. -/
  isReducedRowEchelon_B : IsReducedRowEchelon B

variable {F : Type u} [Field F] {m n : ℕ}

/-- Constructor for `RowReductionSetup` from the displayed source data `A`, `X`, `B` and the
hypotheses `IsUnit X`, `X * A = B`, and `IsReducedRowEchelon B`. -/
def RowReductionSetup.mkRowReductionSetup
    (A : Matrix (Fin m) (Fin n) F) (X : Matrix (Fin m) (Fin m) F)
    (B : Matrix (Fin m) (Fin n) F) (hX : IsUnit X) (hXA : X * A = B)
    (hB : IsReducedRowEchelon B) : RowReductionSetup F m n :=
  ⟨A, X, B, hX, hXA, hB⟩

/-- Specification of `RowReductionSetup`: a record `S` is the bundled setup built from its own data
and hypotheses exactly when all six source components coincide. -/
theorem RowReductionSetup.mk_iff {S : RowReductionSetup F m n} :
    S = RowReductionSetup.mkRowReductionSetup S.A S.X S.B S.isUnit_X S.mul_eq
        S.isReducedRowEchelon_B ↔
      S.A = S.A ∧ S.X = S.X ∧ S.B = S.B ∧ IsUnit S.X ∧ S.X * S.A = S.B ∧
        IsReducedRowEchelon S.B := sorry

/-- Existential specification of `RowReductionSetup`: there is a bundled setup with data `A`, `X`,
`B` exactly when `X` is invertible, `X * A = B`, and `B` is in reduced row echelon form. This is the
unbundled reading of the source's standing hypotheses. -/
theorem RowReductionSetup.exists_iff (A : Matrix (Fin m) (Fin n) F)
    (X : Matrix (Fin m) (Fin m) F) (B : Matrix (Fin m) (Fin n) F) :
    (∃ S : RowReductionSetup F m n, S.A = A ∧ S.X = X ∧ S.B = B) ↔
      IsUnit X ∧ X * A = B ∧ IsReducedRowEchelon B := sorry

end Ch14

end
