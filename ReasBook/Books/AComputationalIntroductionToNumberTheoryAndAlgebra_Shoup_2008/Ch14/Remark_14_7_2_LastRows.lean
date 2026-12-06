/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# The last rows of the row-operation matrix

For the standing Gaussian elimination setup `X * A = B` of §14.5, the candidate kernel vectors of
`A` are the last `m - r` rows of the invertible row-operation matrix `X`, `r` being the pivot count
of the reduced row echelon matrix `B`. This module owns that proof-free row family and its linear
independence, so that later kernel computations can import the row data without the whole
source-facing item.
-/

public section

open Matrix

namespace Ch14

universe u

variable {F : Type u} [Field F]

/-- The `i`-th of the last `m - r` rows of `X`, indexed by `Fin (m - r)`: the row of `X` at
position `r + i` when `r ≤ m`, and the zero row otherwise. The index needs no proof argument. -/
def lastRowVec {m : ℕ} (X : Matrix (Fin m) (Fin m) F) (r : ℕ) (i : Fin (m - r)) :
    Fin m → F :=
  if h : r ≤ m then
    X.row (Fin.cast (Nat.add_comm r (m - r) ▸ Nat.add_sub_of_le h) (Fin.natAdd r i))
  else 0

/-- The row of `X` at position `r + i`, read off from `lastRowVec` when `r ≤ m`. -/
theorem lastRowVec_of_le {m : ℕ} (X : Matrix (Fin m) (Fin m) F) {r : ℕ} (hr : r ≤ m)
    (i : Fin (m - r)) :
    lastRowVec X r i =
      X.row (Fin.cast (Nat.add_comm r (m - r) ▸ Nat.add_sub_of_le hr) (Fin.natAdd r i)) := sorry

/-- The last `m - r` rows of `X` are linearly independent whenever `X` is invertible: they are a
subfamily of the rows of the unit `X`. -/
theorem lastRowVec_linearIndependent {m : ℕ} (X : Matrix (Fin m) (Fin m) F) {r : ℕ}
    (hr : r ≤ m) (hX : IsUnit X) : LinearIndependent F (lastRowVec X r) := sorry

end Ch14

end
