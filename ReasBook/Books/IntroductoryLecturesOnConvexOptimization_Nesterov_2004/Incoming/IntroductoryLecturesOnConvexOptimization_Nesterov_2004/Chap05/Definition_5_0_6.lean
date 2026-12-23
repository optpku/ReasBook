/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat

variable {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (B : Matrix (Fin n) (Fin n) ℝ)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Definition_5_0_6.lean
Definition 5.0.6. Under the substitution `x = By`, the pullback is the precomposition of `f`
with the linear map attached to `B`. By `Function.comp_apply`, its value at `y` is
`f (Matrix.toEuclideanLin B y)`. This construction also applies to singular matrices. -/
#check (Function.comp f (Matrix.toEuclideanLin B) : EuclideanSpace ℝ (Fin n) → ℝ)

/- `Matrix.toEuclideanLin` identifies matrices with linear maps between the corresponding
Euclidean spaces. The bundled continuous linear map `Matrix.toEuclideanCLM B` has the same
underlying function by `Matrix.coe_toEuclideanCLM_eq_toEuclideanLin`. -/
#check (Matrix.toEuclideanLin :
  Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))

/- The coordinate formula evaluates the linear map by multiplying the coordinate vector of
`y` by `B` on the left and viewing the result in Euclidean space. -/
#check (Matrix.toLpLin_apply 2 2 B :
  ∀ y : EuclideanSpace ℝ (Fin n),
    Matrix.toEuclideanLin B y = WithLp.toLp 2 (Matrix.mulVec B (WithLp.ofLp y)))
