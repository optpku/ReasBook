/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Exercise 14.8.11: pairwise orthogonal non-zero row vectors are linearly independent

Shoup Exercise 14.22 (Chapter 14, §14.10). Let `{v_i}_{i = 1}^n` be a family of vectors, where
`v_i ∈ ℝ^{1 × ℓ}` for each `i = 1, …, n`. We say that `{v_i}_{i = 1}^n` is pairwise orthogonal if
`v_i v_jᵀ = 0` for all `i ≠ j`. Show that every pairwise orthogonal family of non-zero vectors over
`ℝ` is linearly independent.

Formalized with row vectors as elements of the canonical Euclidean space
`EuclideanSpace ℝ (Fin ℓ)`: the row `v_i` is the `1 × ℓ` matrix `rowMatrix v i`, and
its product with the column `v_jᵀ` is the `1 × 1` matrix
`rowMatrix v i * (rowMatrix v j)ᵀ`, which agrees with the Euclidean inner product
`⟪v i, v j⟫`. The index family is a finite type `ι`, the formal counterpart of the source's
finite family `i = 1, …, n`. The claim is the canonical mathlib fact
`linearIndependent_of_ne_zero_of_inner_eq_zero`; the theorem below states it in the source's
objects and quantifiers.
-/

public section

open Matrix

namespace Ch14

universe u

variable {ι : Type u} [Fintype ι] {ℓ : ℕ} {v : ι → EuclideanSpace ℝ (Fin ℓ)}

/-- The `1 × ℓ` row matrix `v_i` attached to a vector `v i` of `EuclideanSpace ℝ (Fin ℓ)`:
the source's row vector `v_i ∈ ℝ^{1 × ℓ}`. -/
def rowMatrix (v : ι → EuclideanSpace ℝ (Fin ℓ)) (i : ι) :
    Matrix (Fin 1) (Fin ℓ) ℝ := Matrix.of (fun _ k ↦ v i k)

omit [Fintype ι] in
/-- The source product `v_i v_jᵀ = 0` of two row matrices holds exactly when the scalar dot
product of `v i` and `v j` vanishes. -/
theorem rowMatrix_mul_transpose_eq_zero_iff :
    rowMatrix v i * (rowMatrix v j)ᵀ = 0 ↔ ∑ k, v i k * v j k = 0 := by
  constructor
  · intro h
    have h' := congrFun (congrFun h 0) 0
    simpa [rowMatrix, Matrix.mul_apply, Matrix.zero_apply] using h'
  · intro h
    ext a b
    simp [rowMatrix, Matrix.mul_apply, h]

omit [Fintype ι] in
/-- The scalar dot product of two Euclidean space vectors vanishes exactly when their inner
product vanishes. -/
theorem sum_mul_eq_zero_iff_inner_eq_zero :
    (∑ k, v i k * v j k = 0) ↔ inner ℝ (v i) (v j) = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp [mul_comm]

/-- Exercise 14.8.11: a pairwise orthogonal family of non-zero row vectors over `ℝ` is linearly
independent. Here `v : ι → EuclideanSpace ℝ (Fin ℓ)` is the finite family `{v_i}` of row
vectors in `ℝ^{1 × ℓ}` indexed by a finite type `ι`, corresponding to the source's
`i = 1, …, n`; the hypothesis `hz` says each `v_i` is non-zero, and `ho` encodes pairwise
orthogonality `v_i v_jᵀ = 0` for `i ≠ j` as the product of the `1 × ℓ` row matrix
`rowMatrix v i` with the `ℓ × 1` column matrix `(rowMatrix v j)ᵀ`; the conclusion
is `LinearIndependent ℝ v`. -/
theorem linearIndependent_of_pairwise_orthogonal {ι : Type u} [Fintype ι] {ℓ : ℕ}
    (v : ι → EuclideanSpace ℝ (Fin ℓ))
    (hz : ∀ i, v i ≠ 0)
    (ho : Pairwise fun i j ↦ rowMatrix v i * (rowMatrix v j)ᵀ = 0) :
    LinearIndependent ℝ v := sorry

end Ch14

end

-- Canonical anchors reused by the statement: the Euclidean dot product and its symmetry, the
-- inner product on `EuclideanSpace` as a scalar dot product, and the canonical mathlib lemma
-- identifying a non-zero pairwise orthogonal family as linearly independent.
#check dotProduct
#check dotProduct_comm
#check EuclideanSpace.inner_eq_star_dotProduct
#check linearIndependent_of_ne_zero_of_inner_eq_zero
