/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Remark_14_6_1

/-!
# The pivot sequence of a reduced row echelon matrix

Let `B : Matrix (Fin m) (Fin n) F` be a matrix over a field `F` in reduced row echelon form and
let `p = (p₁, …, p_r)` with `r ≤ m` and `1 ≤ p₁ < p₂ < ⋯ < p_r ≤ n` satisfy the four clauses
below. Such a sequence is uniquely determined by `B`, and is called the pivot sequence of `B`.

- for `i = 1, …, r`, all entries in row `i` of `B` left of `(i, p_i)` are zero, that is
  `B i j = 0` for `j = 1, …, p_i - 1`;
- for `i = 1, …, r`, all entries in column `p_i` of `B` above `(i, p_i)` are zero, that is
  `B i' p_i = 0` for `i' = 1, …, i - 1`;
- for `i = 1, …, r`, we have `B i p_i = 1`;
- all entries in rows `r + 1, …, m` of `B` are zero, that is `B i j = 0` for
  `i = r + 1, …, m` and `j = 1, …, n`.

This notion is owned by `Ch14.IsPivotList B l`, where the list `l : List ℕ` records the pivots
`0`-based via `p_{k+1} = l[k]` (so `l.length = r`); its clauses are exposed by
`Ch14.isPivotList_iff`, and its relation to `Ch14.IsReducedRowEchelon` by
`Ch14.isReducedRowEchelon_iff_exists_isPivotList`.

The source's further remarks on the pivot sequence are recorded in `Ch14.Remark_14_6_1`:
`Ch14.pivotSequence_unique` (uniqueness); `Ch14.pivotSequence_determined_except_free` and
`Ch14.pivotSequence_free_entries_arbitrary` (all entries are determined by the pivot sequence
except the free entries `(i, j)` with `1 ≤ i ≤ r`, `j > p_i`, `j ∉ {p_{i+1}, …, p_r}`, which may
be arbitrary, formalized as `Ch14.IsFreeEntry l i j`); `Ch14.pivotSequence_full_length_eq_one` (an
`n × n` reduced row echelon matrix with pivot sequence of length `n` is the identity); and
`Ch14.pivotSequence_nil_iff` (an empty pivot sequence, `r = 0`, occurs precisely when `B = 0`).

This item is pure canonical reuse: the pivot sequence and its remarks are already stated in the
existing API, so the entry is a labeled `#check` block.
-/

/-
Definition 14.6.2

The pivot sequence `(p₁, …, p_r)` of a reduced row echelon matrix `B` is the unique sequence
with `r ≤ m` and `1 ≤ p₁ < ⋯ < p_r ≤ n` such that each row `i ≤ r` vanishes left of its pivot
`p_i`, each column `p_i` vanishes above the pivot, `B i p_i = 1`, and all rows `i > r` vanish.
In Lean this is `Ch14.IsPivotList B l` with `p_{k+1} = l[k]`, and uniqueness is
`Ch14.pivotSequence_unique`. The context below is the general matrix context of that owner:
`[Field F]`, `m n : ℕ`, `B : Matrix (Fin m) (Fin n) F`, `l : List ℕ`. Up to these
instances the entry consists of the following canonical checks, with no additional declaration.
-/
#check Ch14.IsPivotList
#check Ch14.isPivotList_iff
#check Ch14.isReducedRowEchelon_iff_exists_isPivotList
#check Ch14.IsFreeEntry
#check Ch14.pivotSequence_unique
#check Ch14.pivotSequence_determined_except_free
#check Ch14.pivotSequence_free_entries_arbitrary
#check Ch14.pivotSequence_full_length_eq_one
#check Ch14.pivotSequence_nil_iff
