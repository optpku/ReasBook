/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Remark_14_6_1_Uniqueness

/-!
# Free entries for a pivot sequence

Given a pivot sequence `l` of `B`, all entries of `B` are determined except the entries `(i, j)`
with `i < l.length`, `l[i] < j`, and `j` not among the later pivots; those may be arbitrary
(source, Remark 14.6.1).
-/

public section

namespace Ch14

universe u

variable {F : Type u} [Field F]
variable {m n : ℕ}

/-- `(i, j)` is a free entry for the pivot list `l`: `i` is a pivot row, `j` lies strictly to the
right of the pivot `l[i]` in row `i`, and `j` is not one of the later pivots `l[i+1]`,
`…`, `l[r-1]`. -/
def IsFreeEntry (l : List ℕ) (i : Fin m) (j : Fin n) : Prop :=
  ∃ (k : ℕ) (hk : k < l.length), (i : ℕ) = k ∧ l[k] < (j : ℕ) ∧
    ∀ (t : ℕ) (_ht : k < t) (ht' : t < l.length), l[t] ≠ (j : ℕ)

/-- Entries that are not free are determined by the pivot sequence: two matrices with the same
pivot list `l` that agree on all free entries agree everywhere, hence are equal. -/
theorem eq_of_isPivotList_of_agree_on_free {B C : Matrix (Fin m) (Fin n) F} {l : List ℕ}
    (hlB : IsPivotList B l) (hlC : IsPivotList C l)
    (h : ∀ i j, IsFreeEntry l i j → B i j = C i j) : B = C := sorry

/-- Free entries are arbitrary: changing `B` at positions outside all non-free entries, while
keeping the pivot list `l`, preserves the pivot sequence. -/
theorem isPivotList_of_eq_on_nonfree {B C : Matrix (Fin m) (Fin n) F} {l : List ℕ}
    (hlB : IsPivotList B l) (h : ∀ i j, ¬ IsFreeEntry l i j → B i j = C i j) :
    IsPivotList C l := sorry

end Ch14

end
