/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Matrix.Mul

/-!
# Multiplication laws for matrices (Theorem 14.1.2)

Shoup, §14 "Matrices": for matrices over a coefficient type `R` (here `α`),

(i) `A * (B * C) = (A * B) * C` for `A ∈ R^{m × n}`, `B ∈ R^{n × p}`, `C ∈ R^{p × q}`;
(ii) `A * (C + D) = A * C + A * D` and `(A + B) * C = A * C + B * C`;
(iii) the identity matrix satisfies `A * 1 = A` and `1 * B = B`, hence `C * 1 = C = 1 * C`
  for square `C`;
(iv) `c * (A * B) = (c • A) * B = A * (c • B)`.

Each clause is an existing canonical mathlib law about `Matrix` multiplication —
`Matrix.mul_assoc`, `Matrix.mul_add`, `Matrix.add_mul`, `Matrix.mul_one`, `Matrix.one_mul`,
`Matrix.smul_mul` and `Matrix.mul_smul` — stated for rectangular matrices over
`NonUnitalSemiring`, `NonUnitalNonAssocSemiring` and `NonAssocSemiring` coefficients
(with `DistribMulAction` of the scalars for (iv)). The source's `cA` is the scalar action
`c • A`; the displayed three-term scalar equality of (iv) follows from the two directional
laws by symmetry of equality.
-/

public section

open Matrix

/- Theorem 14.1.2 (1): matrix multiplication is associative. -/
#check (Matrix.mul_assoc : ∀ {l m n o : Type} {α : Type} [NonUnitalSemiring α] [Fintype m] [Fintype n]
  (L : Matrix l m α) (M : Matrix m n α) (N : Matrix n o α), L * M * N = L * (M * N))

/- Theorem 14.1.2 (2): matrix multiplication is left-distributive over matrix addition. -/
#check (Matrix.mul_add : ∀ {m n o : Type} {α : Type} [NonUnitalNonAssocSemiring α] [Fintype n]
  (L : Matrix m n α) (M N : Matrix n o α), L * (M + N) = L * M + L * N)

/- Theorem 14.1.2 (3): matrix multiplication is right-distributive over matrix addition. -/
#check (Matrix.add_mul : ∀ {l m n : Type} {α : Type} [NonUnitalNonAssocSemiring α] [Fintype m]
  (L M : Matrix l m α) (N : Matrix m n α), (L + M) * N = L * N + M * N)

/- Theorem 14.1.2 (4): the identity matrix is a left multiplicative identity. -/
#check (Matrix.one_mul : ∀ {m n : Type} {α : Type} [NonAssocSemiring α] [Fintype m] [DecidableEq m]
  (M : Matrix m n α), (1 : Matrix m m α) * M = M)

/- Theorem 14.1.2 (5): the identity matrix is a right multiplicative identity. -/
#check (Matrix.mul_one : ∀ {m n : Type} {α : Type} [NonAssocSemiring α] [Fintype n] [DecidableEq n]
  (M : Matrix m n α), M * (1 : Matrix n n α) = M)

/- Theorem 14.1.2 (6): scalar multiplication on the left commutes with matrix multiplication. -/
#check (Matrix.smul_mul : ∀ {m n l : Type} {α R : Type} [AddCommMonoid α] [Mul α] [Fintype n]
  [Monoid R] [DistribMulAction R α] [IsScalarTower R α α] (a : R) (M : Matrix m n α)
  (N : Matrix n l α), (a • M) * N = a • (M * N))

/- Theorem 14.1.2 (7): scalar multiplication on the right commutes with matrix multiplication. -/
#check (Matrix.mul_smul : ∀ {m n l : Type} {α R : Type} [AddCommMonoid α] [Mul α] [Fintype n]
  [Monoid R] [DistribMulAction R α] [SMulCommClass R α α] (M : Matrix m n α) (a : R)
  (N : Matrix n l α), M * (a • N) = a • (M * N))

end
