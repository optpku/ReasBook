/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter07.Definition_7_1_extra_1
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Mul
import ReasLib.Optimization.Applications.LeastSquares

-- Source-facing layer: the residual vector and its norm-minimization objective for `A x = b`.
-- Core/canonical owner: the Euclidean matrix action `Matrix.toEuclideanLin A`.
-- Bridge/view: the coordinate formula `WithLp.toLp 2 (A.mulVec x.ofLp - b.ofLp)`, together with
-- the Chapter 7 squared least-squares owner specialized to the linear residual.

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap14/Example_14_6_extra_2.lean
Chapter14 Example 14.6-extra-2 (1): for a linear system `A x = b` with
`A : Matrix (Fin m) (Fin n) ℝ`, right-hand side `b : ℝ^m`, and a chosen norm
`ν : AddGroupNorm (EuclideanSpace ℝ (Fin m))` on the residual space, the associated
data-fitting objective is `x ↦ ν (Matrix.linearResidual A b x)`. Minimizing this objective
formalizes the source problem `min_{x ∈ ℝ^n} ‖A x - b‖`. -/
#check (_root_.Matrix.residualNorm :
  ∀ {n m : ℕ}, AddGroupNorm (EuclideanSpace ℝ (Fin m)) →
    Matrix (Fin m) (Fin n) ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)

/- Chapter14 Example 14.6-extra-2 (2): if the chosen norm in `(14.6.3)` is the Euclidean
`2`-norm, then the resulting data-fitting objective is `x ↦ ‖A x - b‖₂`. -/
#check (_root_.Matrix.euclideanResidualNorm :
  ∀ {n m : ℕ}, Matrix (Fin m) (Fin n) ℝ →
    EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)

#check (_root_.Matrix.linearResidual :
  ∀ {n m : ℕ}, Matrix (Fin m) (Fin n) ℝ →
    EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))

#check (_root_.Matrix.linearResidual_apply :
  ∀ {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)), Matrix.linearResidual A b x = Matrix.toEuclideanLin A x - b)

#check (_root_.Matrix.linearResidual_eq_coordinate :
  ∀ {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)),
    Matrix.linearResidual A b x = WithLp.toLp 2 (A.mulVec x.ofLp - b.ofLp))

#check (_root_.Matrix.residualNorm_apply :
  ∀ {n m : ℕ} (ν : AddGroupNorm (EuclideanSpace ℝ (Fin m)))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)), Matrix.residualNorm ν A b x = ν (Matrix.toEuclideanLin A x - b))

#check (_root_.Matrix.residualNorm_eq_coordinate :
  ∀ {n m : ℕ} (ν : AddGroupNorm (EuclideanSpace ℝ (Fin m)))
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)),
    Matrix.residualNorm ν A b x = ν (WithLp.toLp 2 (A.mulVec x.ofLp - b.ofLp)))

#check (_root_.Matrix.euclideanResidualNorm_apply :
  ∀ {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)), Matrix.euclideanResidualNorm A b x = ‖Matrix.toEuclideanLin A x - b‖)

#check (_root_.Matrix.euclideanResidualNorm_eq_coordinate :
  ∀ {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)),
    Matrix.euclideanResidualNorm A b x = ‖WithLp.toLp 2 (A.mulVec x.ofLp - b.ofLp)‖)

#check (_root_.Matrix.residualNorm_eq_euclideanResidualNorm :
  ∀ {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)),
    Matrix.residualNorm (normAddGroupNorm (EuclideanSpace ℝ (Fin m))) A b =
      Matrix.euclideanResidualNorm A b)

#check (_root_.Matrix.nonlinearLeastSquares_apply_residual :
  ∀ {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)),
    nonlinearLeastSquaresObjective (Matrix.linearResidual A b) x =
      ((1 : ℝ) / 2) * (Matrix.euclideanResidualNorm A b x) ^ (2 : ℕ))
