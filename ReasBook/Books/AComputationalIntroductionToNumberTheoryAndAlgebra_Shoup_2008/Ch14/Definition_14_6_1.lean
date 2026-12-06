/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Remark_14_6_1_PivotList

/-!
# Reduced row echelon form

The canonical owner of the source definition is `Ch14.IsReducedRowEchelon`
(`B : Matrix (Fin m) (Fin n) F` with `[Field F]`); the named pivot-sequence layer is
`Ch14.IsPivotList B l`.
-/

open Ch14

/-
Definition 14.6.1

A matrix `B ∈ F^{m × n}` is in reduced row echelon form if there exists a sequence
`(p₁, …, p_r)` with `0 ≤ r ≤ m` and `1 ≤ p₁ < ⋯ < p_r ≤ n` such that all entries left of and
above each pivot are `0`, each pivot entry is `1`, and all rows after the pivot rows are `0`.

This item identifies an existing notion: the predicate is `Ch14.IsReducedRowEchelon B`, whose
specification `Ch14.isReducedRowEchelon_iff` exposes the clauses in the pivots `r ≤ m` and
`p : Fin r → Fin n`; `Ch14.IsPivotList B l` names the pivot sequence (zero-based `l[k]` for
the one-based `p_{k+1}`).
-/
#check Ch14.IsReducedRowEchelon
#check Ch14.isReducedRowEchelon_iff
#check Ch14.IsPivotList
#check Ch14.isReducedRowEchelon_iff_exists_isPivotList
