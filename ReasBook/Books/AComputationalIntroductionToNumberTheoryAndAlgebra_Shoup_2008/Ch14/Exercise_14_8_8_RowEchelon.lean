/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.Units.Defs
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Exercise_14_8_3_RREF

/-!
# Exercise 14.8.8: row echelon form over a ring

Chapter 14, §14.5 introduces row echelon form for matrices over an *arbitrary ring* `R`: a matrix
`B ∈ R^{m×n}` is in row echelon form when there is a pivot sequence `(p₁, …, p_r)` with
`0 ≤ r ≤ m` and `1 ≤ p₁ < ⋯ < p_r ≤ n` such that

* every entry of row `i` to the left of the pivot `(i, p_i)` is `0`;
* the pivot entry satisfies `B(i, p_i) ≠ 0_R`;
* all rows `r + 1, …, m` are zero.

This is the non-reduced, ring-valued analogue of the field-only `IsReducedRowEchelon` owned by
`Ch14/Exercise_14_8_3_RREF.lean`; the two Gaussian-elimination exercises of §14.5 (Exercise 14.8.8
over `Z_ℓ` and the `Z_{p^e}` exercise) both consume this property.

This module owns the property `IsRowEchelon` together with its pivot-sequence specification
`isRowEchelon_iff`, the bridge `isReducedRowEchelon_isRowEchelon`, and the empty-pivot-sequence
floor example `isRowEchelon_zero`.
-/

public section

namespace Ch14

universe u

variable {R : Type u} [CommRing R]

/-- A matrix `B : Matrix (Fin m) (Fin n) R` over a commutative ring `R` is in *row echelon form*
when there is a pivot-count `r ≤ m` and a strictly increasing pivot map `p : Fin r → Fin n`, with
the `i`-th pivot in row `i` (via the inclusion `Fin r ↪ Fin m`), such that every entry of row `i` to
the left of `B i (p i)` is `0`, every pivot entry `B i (p i)` is nonzero, and every row of index at
least `r` is zero.

The pivot sequence is a genuine source existence, quantified here as `∃ r, ∃ p`; the matrix `B`
itself is never hidden. This is the §14.5 definition over a general ring, so it is not the reduced
variant and it has no condition on entries above the pivots. -/
def IsRowEchelon {m n : ℕ} (B : Matrix (Fin m) (Fin n) R) : Prop :=
  ∃ r : ℕ, ∃ hr : r ≤ m, ∃ p : Fin r → Fin n, StrictMono p ∧
    (∀ i : Fin r, ∀ j : Fin n, (j : ℕ) < (p i : ℕ) → B (Fin.castLE hr i) j = 0) ∧
    (∀ i : Fin r, B (Fin.castLE hr i) (p i) ≠ 0) ∧
    (∀ i : Fin m, r ≤ (i : ℕ) → ∀ j : Fin n, B i j = 0)

/-- Pivot-sequence specification of `IsRowEchelon`: a matrix is in row echelon form exactly when it
admits a pivot-count `r ≤ m` and a strictly increasing pivot map `p : Fin r → Fin n` whose three
defining clauses hold. This is the membership/spec surface exposing the source's pivot data. -/
theorem isRowEchelon_iff {m n : ℕ} {B : Matrix (Fin m) (Fin n) R} :
    IsRowEchelon B ↔
      ∃ r : ℕ, ∃ hr : r ≤ m, ∃ p : Fin r → Fin n, StrictMono p ∧
        (∀ i : Fin r, ∀ j : Fin n, (j : ℕ) < (p i : ℕ) → B (Fin.castLE hr i) j = 0) ∧
        (∀ i : Fin r, B (Fin.castLE hr i) (p i) ≠ 0) ∧
        (∀ i : Fin m, r ≤ (i : ℕ) → ∀ j : Fin n, B i j = 0) := sorry

/-- The zero matrix is in row echelon form, realized by the empty pivot sequence `r = 0`; this is
the source remark that an empty pivot sequence occurs precisely when `B = 0`. -/
theorem isRowEchelon_zero {m n : ℕ} :
    IsRowEchelon (0 : Matrix (Fin m) (Fin n) R) := sorry

/-- Row echelon form with a *fixed* pivot count `r` and pivot map `piv : Fin r → Fin n`: the three
source clauses together with `r ≤ m` and `StrictMono piv`. Unlike `IsRowEchelon`, the pivot data is
an explicit argument, which lets downstream statements project the zero rows and the pivot count
of a given reduction rather than obtaining them existentially. -/
def IsRowEchelonAt {m n : ℕ} (B : Matrix (Fin m) (Fin n) R) (r : ℕ) (piv : Fin r → Fin n) :
    Prop :=
  ∃ hr : r ≤ m, StrictMono piv ∧
    (∀ i : Fin r, ∀ j : Fin n, (j : ℕ) < (piv i : ℕ) → B (Fin.castLE hr i) j = 0) ∧
    (∀ i : Fin r, B (Fin.castLE hr i) (piv i) ≠ 0) ∧
    (∀ i : Fin m, r ≤ (i : ℕ) → ∀ j : Fin n, B i j = 0)

/-- Specification of `IsRowEchelonAt B r piv`: the three row echelon clauses hold for the fixed
pivot count `r` and pivot map `piv`. -/
theorem isRowEchelonAt_iff {m n : ℕ} {B : Matrix (Fin m) (Fin n) R} {r : ℕ}
    {piv : Fin r → Fin n} :
    IsRowEchelonAt B r piv ↔
      ∃ hr : r ≤ m, StrictMono piv ∧
        (∀ i : Fin r, ∀ j : Fin n, (j : ℕ) < (piv i : ℕ) → B (Fin.castLE hr i) j = 0) ∧
        (∀ i : Fin r, B (Fin.castLE hr i) (piv i) ≠ 0) ∧
        (∀ i : Fin m, r ≤ (i : ℕ) → ∀ j : Fin n, B i j = 0) := sorry

/-- The pivot count of a fixed-pivot row echelon form is at most the number of rows. -/
theorem IsRowEchelonAt.r_le {m n : ℕ} {B : Matrix (Fin m) (Fin n) R} {r : ℕ}
    {piv : Fin r → Fin n} (h : IsRowEchelonAt B r piv) : r ≤ m := sorry

/-- The pivot map of a fixed-pivot row echelon form is strictly increasing. -/
theorem IsRowEchelonAt.strictMono {m n : ℕ} {B : Matrix (Fin m) (Fin n) R} {r : ℕ}
    {piv : Fin r → Fin n} (h : IsRowEchelonAt B r piv) : StrictMono piv := sorry

/-- Row `i` of a fixed-pivot row echelon form vanishes to the left of its pivot entry. -/
theorem IsRowEchelonAt.left_eq_zero {m n : ℕ} {B : Matrix (Fin m) (Fin n) R} {r : ℕ}
    {piv : Fin r → Fin n} (h : IsRowEchelonAt B r piv) (i : Fin r) {j : Fin n}
    (hj : (j : ℕ) < (piv i : ℕ)) : B (Fin.castLE h.r_le i) j = 0 := sorry

/-- The pivot entry of a fixed-pivot row echelon form is nonzero. -/
theorem IsRowEchelonAt.pivot_ne_zero {m n : ℕ} {B : Matrix (Fin m) (Fin n) R} {r : ℕ}
    {piv : Fin r → Fin n} (h : IsRowEchelonAt B r piv) (i : Fin r) :
    B (Fin.castLE h.r_le i) (piv i) ≠ 0 := sorry

/-- Every row of index at least the pivot count of a fixed-pivot row echelon form is zero. -/
theorem IsRowEchelonAt.zero_rows {m n : ℕ} {B : Matrix (Fin m) (Fin n) R} {r : ℕ}
    {piv : Fin r → Fin n} (h : IsRowEchelonAt B r piv) {i : Fin m} (hi : r ≤ (i : ℕ))
    (j : Fin n) : B i j = 0 := sorry

/-- Bridge from fixed pivot data to the existential owner `IsRowEchelon`. -/
theorem isRowEchelon_of_isRowEchelonAt {m n : ℕ} {B : Matrix (Fin m) (Fin n) R} {r : ℕ}
    {piv : Fin r → Fin n} (h : IsRowEchelonAt B r piv) : IsRowEchelon B := sorry

/-- Bridge from `IsRowEchelon` to explicit pivot data: a row echelon matrix admits a pivot count
`r ≤ m` and pivot map `piv` satisfying `IsRowEchelonAt B r piv`. -/
theorem exists_isRowEchelonAt {m n : ℕ} {B : Matrix (Fin m) (Fin n) R}
    (h : IsRowEchelon B) : ∃ r : ℕ, ∃ piv : Fin r → Fin n, IsRowEchelonAt B r piv := sorry

/-- Bridge from the field-only reduced owner to the new ring-valued owner: a matrix in reduced row
echelon form is in row echelon form. The two defining clauses that differ (`B i (p i) = 1` and the
vanishing of entries above pivots) are strengthened into the single nonzero-pivot clause. -/
theorem isReducedRowEchelon_isRowEchelon {F : Type u} [Field F] {m n : ℕ}
    {B : Matrix (Fin m) (Fin n) F} (hB : IsReducedRowEchelon B) : IsRowEchelon B := sorry

end Ch14

end
