/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Transpose laws for matrices (Theorem 14.2.1)

Shoup, §14 "Matrices": for `A, B ∈ R^{m × n}`, `C ∈ R^{n × p}` and `c ∈ R`, the transpose
`Mᵀ` (`Matrix.transpose M`, written postfix `ᵀ`) satisfies

(i) `(A + B)ᵀ = Aᵀ + Bᵀ`;
(ii) `(cA)ᵀ = cAᵀ`;
(iii) `(Aᵀ)ᵀ = A`;
(iv) `(AC)ᵀ = CᵀAᵀ`.

Each clause is an existing canonical mathlib law about `Matrix.transpose` — respectively
`Matrix.transpose_add`, `Matrix.transpose_smul`, `Matrix.transpose_transpose` and
`Matrix.transpose_mul` — living at mathlib's natural algebraic level: (i) any `Add α`,
(ii) any `SMul R α`, (iii) any entry type, (iv) `[AddCommMonoid α] [CommMagma α] [Fintype n]`.
The source's `cA` is the scalar action `c • A` and `AC` is matrix multiplication.
-/

public section

open Matrix

-- Theorem 14.2.1 (i) `(A + B)ᵀ = Aᵀ + Bᵀ`
#check @Matrix.transpose_add

-- Theorem 14.2.1 (ii) `(c • A)ᵀ = c • Aᵀ`
#check @Matrix.transpose_smul

-- Theorem 14.2.1 (iii) `Aᵀᵀ = A`
#check @Matrix.transpose_transpose

-- Theorem 14.2.1 (iv) `(A * C)ᵀ = Cᵀ * Aᵀ`
#check @Matrix.transpose_mul

end
