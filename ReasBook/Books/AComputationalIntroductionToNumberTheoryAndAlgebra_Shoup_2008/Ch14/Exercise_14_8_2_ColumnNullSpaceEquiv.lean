/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Exercise_14_8_1_ColumnNullSpace
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Exercise_14_8_2_ColumnNullSpaceBasis

/-!
# The column null space of `A` from the reduced row echelon form `B`

Source Exercise 14.15 (with Exercise 14.14). In the Gaussian elimination setup `X * A = B`, with
`X` an invertible `m × m` matrix and `B` in reduced row echelon form with pivot count `r`, a column
vector `z ∈ F^{n×1}` satisfies `A z = 0` exactly when it satisfies `B z = 0`, because
`X * (A z) = B z` and `X` is invertible. Consequently the column null space of `A` is the column
null space of `B`, so the free-column basis `Ch14.columnNullSpaceBasis` of `B` is also a concrete
basis of `Ch14.columnNullSpace A`.

This module owns the `A`-side transfer:

* `Ch14.mulVec_eq_zero_iff_of_isUnit_mul`: `A *ᵥ z = 0 ↔ B *ᵥ z = 0` when `X * A = B`, `X` a unit;
* `Ch14.columnNullSpace_eq_of_isUnit_mul`: `Ch14.columnNullSpace A = Ch14.columnNullSpace B`;
* `Ch14.columnNullSpaceBasisOfReducedRowEchelon`: the basis of `Ch14.columnNullSpace A` obtained
  from the free columns of `B`, together with its application, membership and dimension specs.
-/

public section

open Matrix

namespace Ch14

universe u

variable {F : Type u} [Field F]

/-- If `X * A = B` with `X` invertible, then `A z = 0` exactly when `B z = 0`. -/
theorem mulVec_eq_zero_iff_of_isUnit_mul {m n : ℕ} (A B : Matrix (Fin m) (Fin n) F)
    {X : Matrix (Fin m) (Fin m) F} (hX : IsUnit X) (hXA : X * A = B) (z : Fin n → F) :
    A *ᵥ z = 0 ↔ B *ᵥ z = 0 := sorry

/-- In the Gaussian elimination setup `X * A = B` with `X` invertible, the column null space of `A`
is the column null space of the reduced row echelon form `B`. -/
theorem columnNullSpace_eq_of_isUnit_mul {m n : ℕ} (A B : Matrix (Fin m) (Fin n) F)
    {X : Matrix (Fin m) (Fin m) F} (hX : IsUnit X) (hXA : X * A = B) :
    columnNullSpace A = columnNullSpace B := sorry

/-- A basis of the column null space of `A`, read off from the free columns of the reduced row
echelon form `B` of `A`: the free-column vectors of `B`, transported along
`columnNullSpace A = columnNullSpace B`. -/
noncomputable def columnNullSpaceBasisOfReducedRowEchelon {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) F) {X : Matrix (Fin m) (Fin m) F} (hX : IsUnit X)
    (hXA : X * A = B) {r : ℕ} (hrB : r ≤ m) {p : Fin r → Fin n} (hp : StrictMono p)
    (hleft : ∀ i : Fin r, ∀ j : Fin n, (j : ℕ) < (p i : ℕ) → B (Fin.castLE hrB i) j = 0)
    (habove : ∀ i' i : Fin r, (i' : ℕ) < (i : ℕ) → B (Fin.castLE hrB i') (p i) = 0)
    (hpiv : ∀ i : Fin r, B (Fin.castLE hrB i) (p i) = 1)
    (hzero : ∀ i : Fin m, r ≤ (i : ℕ) → ∀ j : Fin n, B i j = 0) (hrn : r ≤ n) :
    Module.Basis (Fin (n - r)) F (columnNullSpace A) :=
  (columnNullSpaceBasis B hrB hp hleft habove hpiv hzero hrn).map
    (LinearEquiv.ofEq _ _ (columnNullSpace_eq_of_isUnit_mul A B hX hXA).symm)

/-- Specification of `columnNullSpaceBasisOfReducedRowEchelon`: its `i`-th vector is the
free-column vector of `B` at the free column `freeColumn i`, i.e. the source's vector with `1` at
`freeColumn i`, `0` at the other free columns, and `-B(i', freeColumn i)` at the `i'`-th pivot
column. -/
theorem columnNullSpaceBasisOfReducedRowEchelon_apply {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) F) {X : Matrix (Fin m) (Fin m) F} (hX : IsUnit X)
    (hXA : X * A = B) {r : ℕ} (hrB : r ≤ m) {p : Fin r → Fin n} (hp : StrictMono p)
    (hleft : ∀ i : Fin r, ∀ j : Fin n, (j : ℕ) < (p i : ℕ) → B (Fin.castLE hrB i) j = 0)
    (habove : ∀ i' i : Fin r, (i' : ℕ) < (i : ℕ) → B (Fin.castLE hrB i') (p i) = 0)
    (hpiv : ∀ i : Fin r, B (Fin.castLE hrB i) (p i) = 1)
    (hzero : ∀ i : Fin m, r ≤ (i : ℕ) → ∀ j : Fin n, B i j = 0) (hrn : r ≤ n)
    (q : Fin (n - r)) :
    ((columnNullSpaceBasisOfReducedRowEchelon A B hX hXA hrB hp hleft habove hpiv hzero hrn q :
        columnNullSpace A) : Fin n → F) =
      freeNullVector B hrB hp (freeColumn hrn hp q) := sorry

/-- Membership: each basis vector of the column null space of `A` is annihilated by `A`. -/
theorem columnNullSpaceBasisOfReducedRowEchelon_mem {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) F) {X : Matrix (Fin m) (Fin m) F} (hX : IsUnit X)
    (hXA : X * A = B) {r : ℕ} (hrB : r ≤ m) {p : Fin r → Fin n} (hp : StrictMono p)
    (hleft : ∀ i : Fin r, ∀ j : Fin n, (j : ℕ) < (p i : ℕ) → B (Fin.castLE hrB i) j = 0)
    (habove : ∀ i' i : Fin r, (i' : ℕ) < (i : ℕ) → B (Fin.castLE hrB i') (p i) = 0)
    (hpiv : ∀ i : Fin r, B (Fin.castLE hrB i) (p i) = 1)
    (hzero : ∀ i : Fin m, r ≤ (i : ℕ) → ∀ j : Fin n, B i j = 0) (hrn : r ≤ n)
    (q : Fin (n - r)) :
    A *ᵥ ((columnNullSpaceBasisOfReducedRowEchelon A B hX hXA hrB hp hleft habove hpiv hzero
      hrn q : columnNullSpace A) : Fin n → F) = 0 := sorry

/-- Dimension formula of the source: the column null space of `A` has dimension `n - r`, where `r`
is the pivot count of the reduced row echelon form `B` of `A`. -/
theorem finrank_columnNullSpace_eq_of_isUnit_mul {m n : ℕ} (A B : Matrix (Fin m) (Fin n) F)
    {X : Matrix (Fin m) (Fin m) F} (hX : IsUnit X) (hXA : X * A = B) {r : ℕ} (hrB : r ≤ m)
    {p : Fin r → Fin n} (hp : StrictMono p)
    (hleft : ∀ i : Fin r, ∀ j : Fin n, (j : ℕ) < (p i : ℕ) → B (Fin.castLE hrB i) j = 0)
    (habove : ∀ i' i : Fin r, (i' : ℕ) < (i : ℕ) → B (Fin.castLE hrB i') (p i) = 0)
    (hpiv : ∀ i : Fin r, B (Fin.castLE hrB i) (p i) = 1)
    (hzero : ∀ i : Fin m, r ≤ (i : ℕ) → ∀ j : Fin n, B i j = 0) (hrn : r ≤ n) :
    Module.finrank F (columnNullSpace A) = n - r := sorry

end Ch14

end
