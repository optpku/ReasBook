/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Remark_14_6_1_PivotList
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Remark_14_6_1_Uniqueness
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Remark_14_6_1_FreeEntries
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Remark_14_6_1_Extremes

/-!
# Remark 14.6.1: the pivot sequence of a reduced row echelon matrix

Let `B ∈ F^{m×n}` be a matrix over a field `F` in reduced row echelon form. Its pivot sequence
`(p₁, …, p_r)` is uniquely determined; it is owned here by the named pivot list
`Ch14.IsPivotList B l`, whose bridge to `Ch14.IsReducedRowEchelon` is
`Ch14.isReducedRowEchelon_iff_exists_isPivotList`. This file records the source item as thin
source-facing bridges over that API: uniqueness, the two halves of the free-entry remark (the
entries outside the free positions are determined, and the free entries may be arbitrary), the
identity case for a full-length pivot sequence, and the zero matrix case for the empty pivot
sequence.

The source's `(p₁, …, p_r)` corresponds to `l : List ℕ` with `p_{k+1} = l[k]` (0-based). The
source's free positions `(i, j)` with `i ≤ r`, `j > p_i`, and `j ∉ {p_{i+1}, …, p_r}` are
`Ch14.IsFreeEntry l i j`.
-/

public section

namespace Ch14

universe u

variable {F : Type u} [Field F]
variable {m n : ℕ}

/-- Remark 14.6.1 (1): if `B` is a matrix in reduced row echelon form, the sequence
`(p₁, …, p_r)` of pivots is uniquely determined; this sequence is the pivot sequence of `B`,
represented by the list `l : List ℕ` with `p_{k+1} = l[k]`. -/
theorem pivotSequence_unique {B : Matrix (Fin m) (Fin n) F} {l l' : List ℕ}
    (hB : IsReducedRowEchelon B) (hl : IsPivotList B l) (hl' : IsPivotList B l') :
    l' = l := sorry

/-- Remark 14.6.1 (2): all entries of `B` are determined by the pivot sequence, except the
entries `(i, j)` with `i ≤ r`, `j > p_i`, and `j ∉ {p_{i+1}, …, p_r}`, which may be
arbitrary. This is the determination half: two matrices with the same pivot list that agree
outside the free entries `Ch14.IsFreeEntry l i j` are equal. -/
theorem pivotSequence_determined_except_free {B C : Matrix (Fin m) (Fin n) F} {l : List ℕ}
    (hlB : IsPivotList B l) (hlC : IsPivotList C l)
    (h : ∀ i j, IsFreeEntry l i j → B i j = C i j) : B = C := sorry

/-- Remark 14.6.1 (3): the free entries `(i, j)` with `i ≤ r`, `j > p_i`, and
`j ∉ {p_{i+1}, …, p_r}` may be arbitrary: replacing them by any other values, while keeping the
non-free entries fixed, yields a matrix with the same pivot sequence `l`. -/
theorem pivotSequence_free_entries_arbitrary {B C : Matrix (Fin m) (Fin n) F} {l : List ℕ}
    (hlB : IsPivotList B l) (h : ∀ i j, ¬ IsFreeEntry l i j → B i j = C i j) :
    IsPivotList C l := sorry

/-- Remark 14.6.1 (4): if `B` is an `n × n` matrix in reduced row echelon form whose pivot
sequence has length `n`, then `B` is the `n × n` identity matrix. -/
theorem pivotSequence_full_length_eq_one {B : Matrix (Fin n) (Fin n) F} {l : List ℕ}
    (hB : IsReducedRowEchelon B) (hl : IsPivotList B l) (hlen : l.length = n) : B = 1 := sorry

/-- Remark 14.6.1 (5): an empty pivot sequence (`r = 0`) occurs precisely when `B = 0`. With the
zero-rows reading of `Ch14.IsPivotList` the equivalence covers every shape `m × n`, including
`m = 0`. -/
theorem pivotSequence_nil_iff {B : Matrix (Fin m) (Fin n) F} :
    IsPivotList B [] ↔ B = 0 := sorry

end Ch14

end
