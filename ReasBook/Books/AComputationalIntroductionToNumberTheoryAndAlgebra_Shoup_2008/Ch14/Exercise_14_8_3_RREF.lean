/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.Order.Monotone.Defs

/-!
# Exercise 14.8.3: reduced row echelon form

The source (Chapter 14, §14.4) calls a matrix `B ∈ F^{m×n}` over a field `F` *in reduced row
echelon form* when there is a pivot sequence `(p₁, …, p_r)` with `0 ≤ r ≤ m` and
`1 ≤ p₁ < p₂ < ⋯ < p_r ≤ n` such that

* every entry of row `i` to the left of the pivot `(i, p_i)` is `0`;
* every entry of column `p_i` above `(i, p_i)` is `0`;
* the pivot entry itself satisfies `B(i, p_i) = 1`;
* all rows `r + 1, …, m` are zero.

This module owns the property `IsReducedRowEchelon` together with its pivot-sequence
specification `isReducedRowEchelon_iff` and the two extreme examples `isReducedRowEchelon_zero`
(empty pivot sequence) and `isReducedRowEchelon_one` (full pivot sequence on a square matrix).
The uniqueness theorem of Exercise 14.8.3 is stated in `Ch14/Exercise_14_8_3.lean`.
-/

public section

namespace Ch14

universe u

variable {F : Type u} [Field F]

/-- A matrix `B : Matrix (Fin m) (Fin n) F` over a field `F` is in *reduced row echelon form* when
there is a pivot-count `r ≤ m` and a strictly increasing pivot map `p : Fin r → Fin n`, with the
`i`-th pivot in row `i` (via the inclusion `Fin r ↪ Fin m`), such that every entry of row `i` to
the left of `B i (p i)` is `0`, every entry of column `p i` above `B i (p i)` is `0`, each pivot
entry is
`1`, and every row of index at least `r` is zero. The pivot sequence is a genuine source existence,
quantified here as `∃ r, ∃ p`; the matrix `B` itself is never hidden. -/
def IsReducedRowEchelon {m n : ℕ} (B : Matrix (Fin m) (Fin n) F) : Prop :=
  ∃ r : ℕ, ∃ hr : r ≤ m, ∃ p : Fin r → Fin n, StrictMono p ∧
    (∀ i : Fin r, ∀ j : Fin n, (j : ℕ) < (p i : ℕ) → B (Fin.castLE hr i) j = 0) ∧
    (∀ i' i : Fin r, (i' : ℕ) < (i : ℕ) → B (Fin.castLE hr i') (p i) = 0) ∧
    (∀ i : Fin r, B (Fin.castLE hr i) (p i) = 1) ∧
    (∀ i : Fin m, r ≤ (i : ℕ) → ∀ j : Fin n, B i j = 0)

/-- Pivot-sequence specification of `IsReducedRowEchelon`: a matrix is in reduced row echelon form
exactly when it admits a pivot-count `r ≤ m` and a strictly increasing pivot map `p : Fin r → Fin n`
whose four defining clauses hold. This is the membership/spec surface exposing the source's pivot
data. -/
theorem isReducedRowEchelon_iff {m n : ℕ} {B : Matrix (Fin m) (Fin n) F} :
    IsReducedRowEchelon B ↔
      ∃ r : ℕ, ∃ hr : r ≤ m, ∃ p : Fin r → Fin n, StrictMono p ∧
        (∀ i : Fin r, ∀ j : Fin n, (j : ℕ) < (p i : ℕ) → B (Fin.castLE hr i) j = 0) ∧
        (∀ i' i : Fin r, (i' : ℕ) < (i : ℕ) →
          B (Fin.castLE hr i') (p i) = 0) ∧
        (∀ i : Fin r, B (Fin.castLE hr i) (p i) = 1) ∧
        (∀ i : Fin m, r ≤ (i : ℕ) → ∀ j : Fin n, B i j = 0) := sorry

/-- The zero matrix is in reduced row echelon form, realized by the empty pivot sequence `r = 0`;
this is the source remark that an empty pivot sequence occurs precisely when `B = 0`. -/
theorem isReducedRowEchelon_zero {m n : ℕ} :
    IsReducedRowEchelon (0 : Matrix (Fin m) (Fin n) F) := sorry

/-- A square matrix in reduced row echelon form whose pivot sequence has full length `n` is the
identity; `Matrix.one` realizes the full pivot sequence `p i = i`. This records the source remark
that an `n × n` reduced row echelon matrix with pivot sequence of length `n` is the identity. -/
theorem isReducedRowEchelon_one {n : ℕ} :
    IsReducedRowEchelon (1 : Matrix (Fin n) (Fin n) F) := sorry

end Ch14

end
