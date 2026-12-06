/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Exercise_14_8_8_RowEchelon

/-!
# Row echelon form over an arbitrary ring

The source definition of a matrix in row echelon form over a ring that is not necessarily a field.
-/

public section

/-! **Definition 14.8.6.** Let `R` be an arbitrary ring. A matrix `B ∈ R^{m × n}` is said to be in
row echelon form if there exists a pivot sequence `(p₁, …, p_r)`, with `0 ≤ r ≤ m` and
`1 ≤ p₁ < ⋯ < p_r ≤ n`, such that:

- for `i = 1, …, r`, all of the entries in row `i` of `B` to the left of entry `(i, p_i)` are
  zero;
- for `i = 1, …, r`, we have `B(i, p_i) ≠ 0_R`;
- all entries in rows `r + 1, …, m` of `B` are zero.

The canonical owner is `Ch14.IsRowEchelon B` over `[CommRing R]`, quantifying a pivot count
`r ≤ m` and a strictly increasing pivot map `p : Fin r → Fin n`; the pivot data and clauses are
exposed by `Ch14.isRowEchelon_iff`. The empty pivot sequence is realized by
`Ch14.isRowEchelon_zero`, and `Ch14.isReducedRowEchelon_isRowEchelon` bridges from the field-only
reduced variant. -/

#check Ch14.IsRowEchelon
#check Ch14.isRowEchelon_iff
#check Ch14.isRowEchelon_zero
#check Ch14.isReducedRowEchelon_isRowEchelon

end
