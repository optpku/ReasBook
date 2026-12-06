/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Matrix.Mul

/-!
# Leading rows of a matrix

The concrete family of the first `r` rows of an `m × n` matrix `B`, indexed by the pivot rows
`Fin r` through the inclusion `Fin r ↪ Fin m`. This is proof-free data, usable independently of
any reduced row echelon hypothesis on `B`.
-/

public section

open Matrix

namespace Ch14

universe u

variable {F : Type u}

/-- The first `r` rows of a matrix `B`, indexed by `Fin r` and sent to the row `B.row i` under the
inclusion `Fin r ↪ Fin m`. -/
def leadingRowsReduced {m n : ℕ} (B : Matrix (Fin m) (Fin n) F) {r : ℕ} (hrB : r ≤ m) :
    Fin r → (Fin n → F) :=
  fun i ↦ B.row (Fin.castLE hrB i)

/-- Specification companion of `leadingRowsReduced`: the `i`-th leading row is exactly the row
`B.row i` of `B`, under the inclusion `Fin r ↪ Fin m`. -/
theorem leadingRowsReduced_apply {m n : ℕ} (B : Matrix (Fin m) (Fin n) F) {r : ℕ}
    (hrB : r ≤ m) (i : Fin r) :
    leadingRowsReduced B hrB i = B.row (Fin.castLE hrB i) := sorry

end Ch14

end
