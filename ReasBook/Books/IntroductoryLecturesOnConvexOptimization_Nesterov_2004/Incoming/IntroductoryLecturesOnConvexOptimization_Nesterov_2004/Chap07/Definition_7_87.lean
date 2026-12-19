/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Definition_7_46

open scoped PositiveDefMatrixNorm

/- Definition 7.23 presents the norm induced by a positive-definite matrix and the
inverse-matrix formula for its dual. Remark 6.1.1 presents the centered quadratic prox
function of a seminorm, and Definition 7.46 specializes it to this matrix norm.
For the initial geometry, the primitive data are the positive-definite matrix `G₀`
and the center `x₀`. The induced primal norm `‖x‖[G₀]`, its dual `‖g‖[G₀,*]`, and
the weighted quadratic prox give the three constructions below. -/

section

variable {n : ℕ}
variable (G0 : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef}) (x0 : EuclideanSpace ℝ (Fin n))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Definition_7_87.lean
Definition 7.87 takes the initial estimating function to be the weighted quadratic prox
centered at `x₀` for the norm induced by `G₀`. Its value at `x` is half the squared
weighted norm of `x - x₀`. -/
#check (_root_.Seminorm.quadraticDistanceTo (_root_.positiveDefMatrixNorm G0.1 G0.2) x0 :
  EuclideanSpace ℝ (Fin n) → ℝ)

/- The primal norm is the seminorm induced by the positive-definite matrix `G₀`. -/
#check (_root_.positiveDefMatrixNorm G0.1 G0.2 : Seminorm ℝ (EuclideanSpace ℝ (Fin n)))

/- The dual norm is the support function of the closed `G₀`-unit ball under the Euclidean pairing. -/
#check (_root_.Seminorm.dualNorm (_root_.positiveDefMatrixNorm G0.1 G0.2) :
  EuclideanSpace ℝ (Fin n) → ℝ)

end

/- The primal norm evaluates to `√⟪G₀ x, x⟫`. -/
#check (_root_.positiveDefMatrixNorm_def :
  ∀ {n : ℕ} (G0 : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef}) (x : EuclideanSpace ℝ (Fin n)),
    ‖x‖[G0] = Real.sqrt (inner ℝ ((Matrix.toEuclideanLin G0.1) x) x))

/- The dual norm evaluates to `√⟪g, G₀⁻¹ g⟫`. -/
#check (_root_.positiveDefMatrixNorm_dualNorm_eq_sqrt_inner_inv :
  ∀ {n : ℕ} (G0 : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef}) (g : EuclideanSpace ℝ (Fin n)),
    ‖g‖[G0,*] = Real.sqrt (inner ℝ g ((Matrix.toEuclideanLin G0.1⁻¹) g)))

/- The weighted prox formula from Definition 7.46 gives the value of the initial estimating function. -/
#check (_root_.positiveDefMatrixNorm_quadraticDistanceTo_apply :
  ∀ {n : ℕ} (G0 : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef}) (x0 x : EuclideanSpace ℝ (Fin n)),
    (_root_.positiveDefMatrixNorm G0.1 G0.2).quadraticDistanceTo x0 x =
      (1 / 2 : ℝ) * ‖x - x0‖[G0] ^ (2 : ℕ))
