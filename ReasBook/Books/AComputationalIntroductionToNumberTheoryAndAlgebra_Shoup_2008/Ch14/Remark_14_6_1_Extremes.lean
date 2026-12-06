/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Matrix.Diagonal
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Remark_14_6_1_FreeEntries

/-!
# Extreme pivot sequences

The two extreme cases of Remark 14.6.1: a square reduced row echelon matrix whose pivot sequence
has length `n` is the identity, and the empty pivot sequence occurs precisely for the zero matrix.
-/

public section

namespace Ch14

universe u

variable {F : Type u} [Field F]
variable {m n : ℕ}

/-- If `B` is an `n × n` matrix in reduced row echelon form whose pivot sequence has length `n`,
then `B` is the identity matrix. -/
theorem eq_one_of_isReducedRowEchelon_length {B : Matrix (Fin n) (Fin n) F} {l : List ℕ}
    (hB : IsReducedRowEchelon B) (hl : IsPivotList B l) (hlen : l.length = n) : B = 1 := sorry

/-- An `n × n` matrix is in reduced row echelon form with a pivot sequence of length `n` exactly
when it is the identity matrix. -/
theorem exists_isReducedRowEchelon_length_iff_eq_one {B : Matrix (Fin n) (Fin n) F} :
    (∃ l : List ℕ, IsReducedRowEchelon B ∧ IsPivotList B l ∧ l.length = n) ↔ B = 1 := sorry

/-- `B` has the empty pivot sequence exactly when `B = 0`. Under the zero-rows reading of
`Ch14.IsPivotList`, this equivalence also covers matrices with no rows (`m = 0`); the target
`Ch14.pivotSequence_nil_iff` keeps the source's `m ≠ 0` hypothesis as a consistent wrapper. -/
theorem isPivotList_nil_iff {B : Matrix (Fin m) (Fin n) F} :
    IsPivotList B [] ↔ B = 0 := sorry

end Ch14

end
