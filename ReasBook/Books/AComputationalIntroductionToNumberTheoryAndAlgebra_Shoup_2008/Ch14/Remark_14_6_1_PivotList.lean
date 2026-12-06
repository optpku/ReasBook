/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Matrix.Diagonal
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Exercise_14_8_3_RREF

/-!
# Pivot sequences of matrices in reduced row echelon form

For a matrix `B : Matrix (Fin m) (Fin n) F` over a field `F` in reduced row echelon form, the
pivot sequence `(p₁, …, p_r)` of `Ch14.IsReducedRowEchelon` is uniquely determined. This module
names that sequence as a plain list `l : List ℕ` (the `k`-th pivot is `l[k]`, counted from
`0`) and owns the predicate `Ch14.IsPivotList B l` spelling out the four defining clauses of the
source. The bridge `Ch14.isReducedRowEchelon_iff_exists_isPivotList` identifies this owner with
the existential-pivot form `Ch14.IsReducedRowEchelon`.
-/

public section

namespace Ch14

universe u

variable {F : Type u} [Field F]
variable {m n : ℕ}

/-- `l : List ℕ` is a pivot sequence of the `m × n` matrix `B` over the field `F`: every pivot is a
column index `< n`; the pivots strictly increase; in row `k < l.length` all entries left of the
pivot `l[k]` are `0`, all entries of column `l[k]` above the pivot are `0`, and the pivot entry is
`1`; and all rows with index `≥ l.length` are zero (there are no such rows when `m = 0`, so
`0 : Matrix (Fin 0) (Fin n) F` admits the empty pivot sequence for every `n`). The length of the pivot sequence is at most `m`. -/
@[expose] public def IsPivotList (B : Matrix (Fin m) (Fin n) F) (l : List ℕ) : Prop :=
  (∀ (k : ℕ) (hk : k < l.length), l[k] < n) ∧
    (∀ (k : ℕ) (hk : k + 1 < l.length), l[k] < l[k + 1]) ∧
    (∀ (k : ℕ) (hk : k < l.length) (hk' : k < m) (hk'' : l[k] < n),
        (∀ j : Fin n, (j : ℕ) < l[k] → B ⟨k, hk'⟩ j = 0) ∧
          (∀ i' : Fin m, (i' : ℕ) < k → B i' ⟨l[k], hk''⟩ = 0) ∧
          B ⟨k, hk'⟩ ⟨l[k], hk''⟩ = 1) ∧
      (∀ i : Fin m, l.length ≤ (i : ℕ) → ∀ j : Fin n, B i j = 0) ∧ l.length ≤ m

/-- Specification lemma for `Ch14.IsPivotList`, unfolding the four source clauses. -/
theorem isPivotList_iff {B : Matrix (Fin m) (Fin n) F} {l : List ℕ} :
    IsPivotList B l ↔
      (∀ (k : ℕ) (hk : k < l.length), l[k] < n) ∧
        (∀ (k : ℕ) (hk : k + 1 < l.length), l[k] < l[k + 1]) ∧
        (∀ (k : ℕ) (hk : k < l.length) (hk' : k < m) (hk'' : l[k] < n),
            (∀ j : Fin n, (j : ℕ) < l[k] → B ⟨k, hk'⟩ j = 0) ∧
              (∀ i' : Fin m, (i' : ℕ) < k → B i' ⟨l[k], hk''⟩ = 0) ∧
              B ⟨k, hk'⟩ ⟨l[k], hk''⟩ = 1) ∧
          (∀ i : Fin m, l.length ≤ (i : ℕ) → ∀ j : Fin n, B i j = 0) ∧ l.length ≤ m := sorry

/-- A pivot sequence has at most one pivot per row: `l.length ≤ m`. -/
theorem isPivotList_length_le {B : Matrix (Fin m) (Fin n) F} {l : List ℕ}
    (h : IsPivotList B l) : l.length ≤ m := sorry

/-- The pivot entries are `1`: if `l` is a pivot sequence of `B` and `k < l.length`, then
`B k (l[k]) = 1`. -/
theorem isPivotList_entry {B : Matrix (Fin m) (Fin n) F} {l : List ℕ} (h : IsPivotList B l)
    (k : ℕ) (hk : k < l.length) (hk' : k < m) (hk'' : l[k] < n) :
    B ⟨k, hk'⟩ ⟨l[k], hk''⟩ = 1 := sorry

/-- Entries left of a pivot are `0`: if `k < l.length`, `k < m` and `j : Fin n` satisfies
`(j : ℕ) < l[k]`, then `B k j = 0`. -/
theorem isPivotList_left_zero {B : Matrix (Fin m) (Fin n) F} {l : List ℕ} (h : IsPivotList B l)
    (k : ℕ) (hk : k < l.length) (hk' : k < m) (j : Fin n) (hj : (j : ℕ) < l[k]) :
    B ⟨k, hk'⟩ j = 0 := sorry

/-- Entries of a pivot column above the pivot are `0`: if `k < l.length`, `i' < k` and
`l[k] < n`, then `B i' (l[k]) = 0`. -/
theorem isPivotList_above_zero {B : Matrix (Fin m) (Fin n) F} {l : List ℕ}
    (h : IsPivotList B l) (k : ℕ) (hk : k < l.length) (hk'' : l[k] < n)
    (i' : Fin m) (hi : (i' : ℕ) < k) : B i' ⟨l[k], hk''⟩ = 0 := sorry

/-- All rows at or below index `l.length` are zero. -/
theorem isPivotList_below_zero {B : Matrix (Fin m) (Fin n) F} {l : List ℕ}
    (h : IsPivotList B l) (i : Fin m) (hi : l.length ≤ (i : ℕ)) (j : Fin n) : B i j = 0 := sorry

/-- A matrix with a named pivot sequence is in reduced row echelon form. -/
theorem isReducedRowEchelon_of_isPivotList {B : Matrix (Fin m) (Fin n) F} {l : List ℕ}
    (h : IsPivotList B l) : IsReducedRowEchelon B := sorry

/-- A matrix in reduced row echelon form admits a named pivot list. -/
theorem exists_isPivotList_of_isReducedRowEchelon {B : Matrix (Fin m) (Fin n) F}
    (hB : IsReducedRowEchelon B) : ∃ l : List ℕ, IsPivotList B l := sorry

/-- Bridge between the existential-pivot owner `Ch14.IsReducedRowEchelon` and the named pivot
sequence: `B` is in reduced row echelon form exactly when it admits a pivot list. -/
theorem isReducedRowEchelon_iff_exists_isPivotList {B : Matrix (Fin m) (Fin n) F} :
    IsReducedRowEchelon B ↔ ∃ l : List ℕ, IsPivotList B l := sorry

end Ch14

end
