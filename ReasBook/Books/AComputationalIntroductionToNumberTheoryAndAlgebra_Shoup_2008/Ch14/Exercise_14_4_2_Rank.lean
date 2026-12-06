/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Data.Fintype.Card

/-!
# Row-action zero set of a matrix and its kernel-count bound

This module owns the reusable primitive behind Shoup, Exercise 14.4: for a matrix
`A : Matrix (Fin m) (Fin n) F` over a finite field `F`, the set of row vectors `v : Fin m → F`
with `v ᵥ* A = 0`, i.e. the kernel of the row action `λ_A = Matrix.vecMulLinear A` cut out as a
`Finset`. The membership specification, the bridge to the kernel submodule, and the cardinality
bound `|F| · #{v : v ᵥ* A = 0} ≤ |F|^m` used by §14.4–§14.8 counting arguments live here, so
later items can import this owner without the source-facing probability exercise.
-/

public section

open Matrix

namespace Ch14

universe u

variable {F : Type u} [Field F] [Fintype F] [DecidableEq F]

/-- The *row-action zero set* of a matrix `A : Matrix (Fin m) (Fin n) F`: the set of row vectors
`v : Fin m → F` with `v ᵥ* A = 0`. This is the source's bad-vector set for the row action `λ_A`. -/
def rowMulZeroSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) : Finset (Fin m → F) :=
  Finset.univ.filter (fun v ↦ v ᵥ* A = 0)

/-- Membership specification of the row-action zero set: `v ∈ rowMulZeroSet A` exactly when
`v ᵥ* A = 0`. -/
theorem mem_rowMulZeroSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) (v : Fin m → F) :
    v ∈ rowMulZeroSet A ↔ v ᵥ* A = 0 := by
  simp [rowMulZeroSet]

/-- Bridge from the row-action zero set to the kernel of the row action: the underlying set of
`rowMulZeroSet A` is the kernel of `Matrix.vecMulLinear A`. -/
theorem coe_rowMulZeroSet_eq_kernel {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) :
    (↑(rowMulZeroSet A) : Set (Fin m → F)) = (LinearMap.ker A.vecMulLinear : Set (Fin m → F)) := by
  ext v
  simp [rowMulZeroSet, LinearMap.mem_ker]

/-- Core counting bound for Exercise 14.4: if `A : Matrix (Fin m) (Fin n) F` is non-zero over a
finite field `F`, then the number of row vectors `v` with `v ᵥ* A = 0`, multiplied by `|F|`, is at
most `|F|^m`. Equivalently the row-action kernel has at most `|F|^(m-1)` elements. -/
theorem card_rowMulZeroSet_mul_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) (hA : A ≠ 0) :
    Fintype.card F * (rowMulZeroSet A).card ≤ Fintype.card F ^ m :=
  sorry

/-- Division-free form of the counting bound for Exercise 14.4: for a non-zero matrix `A` with
`m ≠ 0`, the row-action zero set has at most `|F|^(m-1)` elements. -/
theorem card_rowMulZeroSet_le_pow {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) (hA : A ≠ 0)
    (hm : m ≠ 0) :
    (rowMulZeroSet A).card ≤ Fintype.card F ^ (m - 1) :=
  sorry

end Ch14

end
