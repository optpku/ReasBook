/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Exercise_14_8_8_RowEchelon
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.MatrixEncoding
public import Mathlib.Data.Int.GCD

/-!
# Exercise 14.8.8: row reduction over `Z_ℓ` by invertible row operations

Chapter 14, §14.5 lets `R` be an arbitrary ring and calls `B ∈ R^{m×n}` *in row echelon form* when
it admits a pivot sequence with the three conditions recorded by `Ch14.IsRowEchelon` (owned by
`Ch14/Exercise_14_8_8_RowEchelon.lean`).

The source exercise fixes the ring `R = Z_ℓ` (`ℓ > 1` an integer) and, given `A ∈ R^{m×n}`, asks to
compute `X ∈ R^{m×m}` and `B ∈ R^{m×n}` with `X A = B`, `X` invertible, and `B` in row echelon form.
The algebraic content is the existence statement below: over `ZMod ℓ`, every matrix `A` is carried
by an invertible row operation `X` to a row echelon matrix `B`. The row equation `X A = B` is matrix
multiplication `*` on `Matrix (Fin m) (Fin n) (ZMod ℓ)`, and "`X` is invertible" is `IsUnit X`.

Non-goal: the source's efficiency demand (`O(m n (m + n) len(ℓ)²)` time) and its Bézout "rotation"
hint are algorithmic-complexity and proof-method content; they are not assertion-level mathematics
and are deliberately not encoded here as hypotheses or as a cost field.
-/

public section

namespace Ch14

/-- Exercise 14.8.8: for the ring `R = ZMod ℓ` (`ℓ > 1` an integer) and an arbitrary matrix
`A : Matrix (Fin m) (Fin n) (ZMod ℓ)`, there exist `X : Matrix (Fin m) (Fin m) (ZMod ℓ)` and
`B : Matrix (Fin m) (Fin n) (ZMod ℓ)` with `X * A = B`, `X` invertible (`IsUnit X`), and `B` in row
echelon form (`IsRowEchelon B`). -/
theorem row_echelon_reduction_exists (ℓ m n : ℕ) (A : Matrix (Fin m) (Fin n) (ZMod ℓ)) :
    ∃ X : Matrix (Fin m) (Fin m) (ZMod ℓ),
      ∃ B : Matrix (Fin m) (Fin n) (ZMod ℓ), X * A = B ∧ IsUnit X ∧ IsRowEchelon B := sorry

end Ch14

end

-- Canonical anchors reused by the statement: matrix multiplication, the ring `ZMod ℓ`, the
-- invertibility predicate standing for "`X` is an invertible `m × m` matrix", and the row-echelon
-- owner with its pivot-sequence specification.
#check @Matrix.mul_apply
#check @IsUnit
#check @ZMod
#check @Ch14.IsRowEchelon
#check @Ch14.isRowEchelon_iff

/-! Bézout rotations for printed Exercise 14.20. -/
@[expose] public section
namespace ANTLocal.Ch14.CompositeElimination
open Matrix ANTLocal.IntRAM ANTLocal.MatrixEncoding

def rotateRows {modulus m n : ℕ} (C : Matrix (Fin m) (Fin n) (ZMod modulus))
    (r i : Fin m) (a b : ℤ) : Matrix (Fin m) (Fin n) (ZMod modulus) :=
  let d : ℤ := Int.gcd a b
  let s := Int.gcdA a b
  let t := Int.gcdB a b
  fun k j =>
    if k = r then (s : ZMod modulus) * C r j + (t : ZMod modulus) * C i j
    else if k = i then ((-(b / d) : ℤ) : ZMod modulus) * C r j +
      ((a / d : ℤ) : ZMod modulus) * C i j
    else C k j

theorem rotation_is_invertible (modulus m : ℕ) (r i : Fin m) (hri : r ≠ i)
    (a b : ℤ) (hd : Int.gcd a b ≠ 0) :
    IsUnit (rotateRows (1 : Matrix (Fin m) (Fin m) (ZMod modulus)) r i a b) := by sorry

theorem rotation_zeroes_pivot_column {modulus m n : ℕ}
    (C : Matrix (Fin m) (Fin n) (ZMod modulus)) (r i : Fin m) (hri : r ≠ i)
    (j : Fin n) (a b : ℤ) (hd : Int.gcd a b ≠ 0)
    (ha : C r j = (a : ZMod modulus)) (hb : C i j = (b : ZMod modulus)) :
    rotateRows C r i a b r j = (Int.gcd a b : ZMod modulus) ∧
      rotateRows C r i a b i j = 0 := by sorry

theorem row_echelon_reduction_bit_time :
    ∃ program : Program, ∃ C Cmem dmem : ℕ, 0 < C ∧
      ∀ (modulus m n : ℕ), 1 < modulus → 0 < m → 0 < n →
        ∀ A : Matrix (Fin m) (Fin n) (ZMod modulus),
          ∃ X : Matrix (Fin m) (Fin m) (ZMod modulus),
          ∃ B : Matrix (Fin m) (Fin n) (ZMod modulus),
            X * A = B ∧ IsUnit X ∧ _root_.Ch14.IsRowEchelon B ∧
              ComputesWithin program
                ([(modulus : ℤ), (m : ℤ), (n : ℤ)] ++ residueEntries A)
                (residueEntries X ++ residueEntries B)
                ((C * m * n * (m + n) * bitLength (modulus : ℤ) ^ 2 : ℕ) : ℝ) Cmem dmem := by
  sorry

end ANTLocal.Ch14.CompositeElimination
