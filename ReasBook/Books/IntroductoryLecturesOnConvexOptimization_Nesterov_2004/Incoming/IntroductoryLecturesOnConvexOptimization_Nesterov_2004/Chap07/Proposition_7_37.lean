/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Definition_7_23
import ReasLib.Optimization.QuasiNewton.RankOne

open scoped Matrix PositiveDefMatrixNorm

variable {n : ℕ}

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Proposition_7_37.lean
Proposition 7.37 gives the Hessian update for a quadratic estimating function with
positive-definite Hessian `Gk` in the relative-accuracy quasi-Newton scheme. The update uses
the squared dual norm induced by `Gk`, and its inverse satisfies the Sherman–Morrison identity. -/
#check (_root_.Matrix.rankOneHessianUpdate_eq_and_inv :
  ∀ {δ : ℝ}, δ ∈ Set.Ioo (0 : ℝ) 1 →
    ∀ (Gk : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef}) (gk : EuclideanSpace ℝ (Fin n)),
      Matrix.rankOneHessianUpdate δ Gk gk =
        Gk.1 + ((δ / (1 - δ)) / ‖gk‖[Gk,*] ^ 2) • Matrix.vecMulVec gk.ofLp gk.ofLp ∧
      (Matrix.rankOneHessianUpdate δ Gk gk)⁻¹ =
        Gk.1⁻¹ - (δ / ‖gk‖[Gk,*] ^ 2) •
          (Gk.1⁻¹ * Matrix.vecMulVec gk.ofLp gk.ofLp * Gk.1⁻¹))

#check (_root_.Matrix.rankOneHessianUpdate :
  ℝ → {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef} →
    EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)

#check (_root_.Matrix.rankOneHessianUpdate_def :
  ∀ (δ : ℝ) (G : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef}) (g : EuclideanSpace ℝ (Fin n)),
    Matrix.rankOneHessianUpdate δ G g =
      G.1 + ((δ / (1 - δ)) / ‖g‖[G,*] ^ 2) • Matrix.vecMulVec g.ofLp g.ofLp)

#check (_root_.Matrix.rankOneHessianUpdate_posDef :
  ∀ {δ : ℝ}, δ ∈ Set.Ioo (0 : ℝ) 1 →
    ∀ (G : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef}) (g : EuclideanSpace ℝ (Fin n)),
      (Matrix.rankOneHessianUpdate δ G g).PosDef)
