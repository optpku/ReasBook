/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Matrix.GramOperator
import ReasLib.Analysis.Matrix.SymmetricFrobenius

open scoped BigOperators Matrix

section

open scoped Matrix.Norms.Frobenius

variable (p n : ℕ)

set_option linter.hashCommand false

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Definition_7_21.lean
For real square coefficient matrices, the operator on Euclidean coefficients is `L†L`,
where `L x = ∑ i, x i • A i` and the adjoint uses the Frobenius pairing.
Its matrix in the standard orthonormal basis is the Frobenius Gram matrix. -/
#check (_root_.Matrix.gramOperator :
  (Fin p → Matrix (Fin n) (Fin n) ℝ) →
    EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin p))

#check (_root_.Matrix.linearCombination :
  (Fin p → Matrix (Fin n) (Fin n) ℝ) →
    EuclideanSpace ℝ (Fin p) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ)

#check (_root_.Matrix.linearCombination_apply :
  ∀ (A : Fin p → Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin p)),
    Matrix.linearCombination A x = ∑ i, x i • A i)

/- The matrix view is the Frobenius Gram matrix of the coefficient family. -/
#check (_root_.Matrix.gram ℝ :
  (Fin p → Matrix (Fin n) (Fin n) ℝ) → Matrix (Fin p) (Fin p) ℝ)

#check (_root_.Matrix.gram_apply_eq_sum_mul :
  ∀ (A : Fin p → Matrix (Fin n) (Fin n) ℝ) (i j : Fin p),
    Matrix.gram ℝ A i j = ∑ a, ∑ b, A i a b * A j a b)

#check (_root_.Matrix.inner_gramOperator_self :
  ∀ (A : Fin p → Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin p)),
    inner ℝ (Matrix.gramOperator A x) x =
      ∑ a, ∑ b, Matrix.linearCombination A x a b * Matrix.linearCombination A x a b)

#check (_root_.Matrix.toMatrixOrthonormal_gramOperator :
  ∀ (A : Fin p → Matrix (Fin n) (Fin n) ℝ),
    LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun (Fin p) ℝ)
        (Matrix.gramOperator A) = Matrix.gram ℝ A)

#check (_root_.Matrix.gramOperator_eq_toEuclideanLin_gram :
  ∀ (A : Fin p → Matrix (Fin n) (Fin n) ℝ),
    Matrix.gramOperator A = Matrix.toEuclideanLin (Matrix.gram ℝ A))

/- The square Gram operator is the adjoint composite for the Frobenius pairing. -/
example (A : Fin p → Matrix (Fin n) (Fin n) ℝ) :
    Matrix.gramOperator A = (Matrix.linearCombination A).adjoint ∘ₗ Matrix.linearCombination A :=
  rfl


end

variable {p n : ℕ}

-- Definition 7.45 and Proposition 7.5 infer the ambient square-matrix Inner. The symmetric
-- Gram comparison needs the identity-induced projection used by the symmetric submodule.
private noncomputable instance (priority := low) ambientSquareMatrixInner {n : ℕ} :
    Inner ℝ (Matrix (Fin n) (Fin n) ℝ) :=
  (Matrix.identityFrobeniusInnerProductSpace (n := n)).toInner

/-- The identity-induced pairing on real square matrices is the sum of entrywise products. -/
private theorem identityFrobeniusInner_eq_sum_mul
    (A B : Matrix (Fin n) (Fin n) ℝ) :
    inner ℝ A B = ∑ i : Fin n, ∑ j : Fin n, A i j * B i j := by
  change Matrix.trace (B * 1 * Aᵀ) = _
  rw [mul_one, Matrix.trace_mul_comm B Aᵀ]
  exact trace_transpose_mul_eq_sum_entrywise_mul A B

/-- The Frobenius trace self-pairing is the entrywise sum of squares. -/
private theorem matrixTraceMulOneTranspose_eq_sumSquares (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.trace (A * 1 * Aᵀ) = ∑ i : Fin n, ∑ j : Fin n, A i j * A i j :=
  identityFrobeniusInner_eq_sum_mul A A

/-- The identity-induced square-matrix adjoint gives the same Gram operator as the
entrywise Frobenius adjoint. -/
private theorem gramOperator_eq_identityFrobenius_adjoint_comp
    (A : Fin p → Matrix (Fin n) (Fin n) ℝ) :
    Matrix.gramOperator A =
      (@LinearMap.adjoint ℝ (EuclideanSpace ℝ (Fin p)) (Matrix (Fin n) (Fin n) ℝ) _
        _ Matrix.identityFrobeniusNormedAddCommGroup _ Matrix.identityFrobeniusInnerProductSpace
        _ _ (Matrix.linearCombination A)) ∘ₗ Matrix.linearCombination A := by
  ext x : 1
  apply ext_inner_right ℝ
  intro y
  simp only [Matrix.gramOperator, LinearMap.comp_apply, LinearMap.adjoint_inner_left]
  exact (Matrix.frobenius_inner_eq_sum_mul _ _).trans
    (identityFrobeniusInner_eq_sum_mul _ _).symm

/-- The coefficient map of a real square matrix family sends `x` to `∑ i, x i • A i`. -/
noncomputable abbrev linearMatrixCombination (A : Fin p → Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin p) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  Matrix.linearCombination A

/-- Evaluating the square-matrix coefficient map gives the coefficient-weighted matrix sum. -/
theorem linearMatrixCombination_apply
    (A : Fin p → Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    linearMatrixCombination A x = ∑ i : Fin p, x i • A i :=
  Matrix.linearCombination_apply A x

/-- The Gram entry for the identity-induced Frobenius pairing is the sum of the entrywise
products of the two corresponding square matrices. -/
theorem matrix_gram_apply_eq_entrywise_sum
    (A : Fin p → Matrix (Fin n) (Fin n) ℝ) (i j : Fin p) :
    Matrix.gram ℝ A i j = ∑ a : Fin n, ∑ b : Fin n, A i a b * A j a b := by
  rw [Matrix.gram_apply]
  exact identityFrobeniusInner_eq_sum_mul (A i) (A j)

/-- The identity-induced and entrywise Frobenius pairings give the same square Gram matrix. -/
private theorem frobeniusGram_eq_identityFrobeniusGram
    (A : Fin p → Matrix (Fin n) (Fin n) ℝ) :
    @Matrix.gram _ _ ℝ Matrix.frobeniusInner A = Matrix.gram ℝ A := by
  ext i j
  exact (Matrix.gram_apply_eq_sum_mul A i j).trans
    (matrix_gram_apply_eq_entrywise_sum A i j).symm

/-- In standard orthonormal coordinates the Gram operator has the identity-induced Gram matrix. -/
private theorem toMatrixOrthonormal_gramOperator_eq_identityFrobeniusGram
    (A : Fin p → Matrix (Fin n) (Fin n) ℝ) :
    LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun (Fin p) ℝ)
        (Matrix.gramOperator A) = Matrix.gram ℝ A :=
  (Matrix.toMatrixOrthonormal_gramOperator A).trans (frobeniusGram_eq_identityFrobeniusGram A)

/-- The identity-induced square Gram matrix represents the Gram operator on Euclidean space. -/
private theorem gramOperator_eq_toEuclideanLin_identityFrobeniusGram
    (A : Fin p → Matrix (Fin n) (Fin n) ℝ) :
    Matrix.gramOperator A = Matrix.toEuclideanLin (Matrix.gram ℝ A) :=
  (Matrix.gramOperator_eq_toEuclideanLin_gram A).trans
    (congrArg Matrix.toEuclideanLin (frobeniusGram_eq_identityFrobeniusGram A))
