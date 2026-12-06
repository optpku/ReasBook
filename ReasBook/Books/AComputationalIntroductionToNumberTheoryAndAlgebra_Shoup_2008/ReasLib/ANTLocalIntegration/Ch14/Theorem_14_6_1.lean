/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Theorem_14_6_1_PivotColumns
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Remark_14_7_1_LeadingRows
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Source Theorem 14.7 (pipeline label Theorem 14.6.1): rows and pivot columns of a reduced row
echelon matrix

Let `B : Matrix (Fin m) (Fin n) F` be a matrix over a field `F` in reduced row echelon form with
pivot sequence `(p₁, …, p_r)`, encoded as the list `l : List ℕ` with `Ch14.IsPivotList B l`
(the source's one-based `p_k` is the zero-based `l[k]`). Then the first `r` rows of `B` form a
linearly independent family, the pivot columns `p₁, …, p_r` of `B` form a linearly independent
family, and the pivot columns span the column space `LinearMap.range B.mulVecLin` (the image of
`v ↦ B *ᵥ v`); consequently every non-pivot column is a linear combination of the pivot columns.
-/

public section

open Matrix

namespace Ch14

universe u

variable {F : Type u} [Field F]

/-- Theorem 14.6.1 (1). The source's Theorem 14.7 clause (i). Let `B : Matrix (Fin m) (Fin n) F`
be a matrix over a field `F` in reduced row echelon form with pivot sequence `(p₁, …, p_r)`, given
by the list `l` with `Ch14.IsPivotList B l` (the source's one-based `p_k` is the zero-based
`l[k]`, and `r = l.length ≤ m`). Then rows `1, …, r` of `B`, i.e. the concrete family
`Ch14.leadingRowsReduced B (isPivotList_length_le hB)` indexed by `Fin l.length`, form a linearly
independent family of vectors in `F^n`. -/
theorem leadingRows_linearIndependent_of_isPivotList {m n : ℕ} (B : Matrix (Fin m) (Fin n) F)
    {l : List ℕ} (hB : IsPivotList B l) :
    LinearIndependent F (leadingRowsReduced B (isPivotList_length_le hB)) := sorry

/-- Theorem 14.6.1 (2). The source's Theorem 14.7 clause (ii). Let `B : Matrix (Fin m) (Fin n) F`
be a matrix over a field `F` in reduced row echelon form with pivot sequence `(p₁, …, p_r)`, given
by the list `l` with `Ch14.IsPivotList B l`, with the source's one-based `p_k` the zero-based
`l[k]`. Then:

(a) the pivot columns `p₁, …, p_r`, i.e. the family `Ch14.pivotColumns B hl`, form a linearly
independent family of vectors in `F^m`;

(b) the pivot columns span the column space `LinearMap.range B.mulVecLin` of `B`; by
`Matrix.range_mulVecLin` this says the span of all columns of `B` is the span of the pivot columns,
so every column of `B`, in particular every non-pivot column, is a linear combination of the pivot
columns `p₁, …, p_r`. -/
theorem pivotColumns_reducedRowEchelon {m n : ℕ} (B : Matrix (Fin m) (Fin n) F)
    {l : List ℕ} (hl : IsPivotList B l) :
    LinearIndependent F (pivotColumns B hl) ∧
      Submodule.span F (Set.range (pivotColumns B hl)) = LinearMap.range B.mulVecLin := sorry

end Ch14

end
