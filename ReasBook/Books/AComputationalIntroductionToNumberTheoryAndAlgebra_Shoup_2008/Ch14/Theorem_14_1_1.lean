/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# The module structure on `R^{m × n}` (Theorem 14.1.1)

Shoup, §14.1 "Basic definitions and properties": for a ring `R`, with matrix addition
`(A + B)(i, j) = A(i, j) + B(i, j)` and scalar multiplication `(cA)(i, j) = c A(i, j)`
as defined previously, `R^{m × n}` is an `R`-module; the zero matrix `0_R^{m × n}`,
all of whose entries are `0_R`, is the additive identity; and the additive inverse of
`A ∈ R^{m × n}` is the matrix with `(i, j)` entry `-A(i, j)`.

Matrices `R^{m × n}` are represented by `Matrix m n R`, a reducibly entrywise function
`m → n → R`. The instances `Matrix.addCommGroup` and `Matrix.module` put the additive
group and `R`-module structure on `Matrix m n R`, and the entrywise rules are
`Matrix.zero_apply`, `Matrix.add_apply`, `Matrix.smul_apply` and `Matrix.neg_apply`.
-/

public section

open Matrix

universe u

variable (R : Type u) [Ring R] (m n : Type u)

/-- Theorem 14.1.1 (1). For a ring `R`, `R^{m × n}` with entrywise addition
`(A + B)(i, j) = A(i, j) + B(i, j)` and entrywise scalar multiplication
`(cA)(i, j) = c A(i, j)` is an `R`-module. -/
example : Module R (Matrix m n R) := inferInstance
#check @Matrix.addCommGroup
#check @Matrix.add_apply
#check @Matrix.smul_apply

/- Theorem 14.1.1 (2). The zero matrix `0_R^{m × n}`, all of whose entries are `0_R`,
is the additive identity. The two-sided identity laws `0 + A = A` and `A + 0 = A` follow
from `zero_add` and `add_zero` for the additive group of `Matrix m n R`. -/
#check @Matrix.zero_apply

/- Theorem 14.1.1 (3). The additive inverse of `A ∈ R^{m × n}` is the matrix whose
`(i, j)` entry is `-A(i, j)`. -/
#check @Matrix.neg_apply
