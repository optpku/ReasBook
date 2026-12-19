/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Definition_6_11
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Definition_6_6
import ReasLib.Optimization.Problems.SimplexSaddlePoint

open scoped StandardSimplex

variable {n m : ℕ+}

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Definition_6_12.lean
Definition 6.12 [Simplex saddle-point problem and primal–dual nonsmooth forms].
The matrix `A : ℝⁿ → ℝᵐ` and linear terms `c ∈ ℝⁿ` and `b ∈ ℝᵐ` determine
the simplex saddle-point problem and its structured objective model on the Euclidean
simplices `Δ_n` and `Δ_m`.
-/
#check (_root_.SimplexSaddlePointProblem.toStructuredObjectiveModel :
  SimplexSaddlePointProblem n m →
    StructuredObjectiveModel (EuclideanSpace ℝ (Fin (n : ℕ))) (EuclideanSpace ℝ (Fin (m : ℕ))))

#check (_root_.SimplexSaddlePointProblem : ℕ+ → ℕ+ → Type)

#check (_root_.SimplexSaddlePointProblem.linearMap :
  SimplexSaddlePointProblem n m →
    EuclideanSpace ℝ (Fin (n : ℕ)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m : ℕ)))

#check (_root_.SimplexSaddlePointProblem.saddleFunction :
  SimplexSaddlePointProblem n m → Δ[n] → Δ[m] → ℝ)

#check (_root_.SimplexSaddlePointProblem.primalObjective :
  SimplexSaddlePointProblem n m → Δ[n] → ℝ)

#check (_root_.SimplexSaddlePointProblem.dualObjective :
  SimplexSaddlePointProblem n m → Δ[m] → ℝ)

#check (_root_.SimplexSaddlePointProblem.saddleFunction_apply :
  ∀ (problem : SimplexSaddlePointProblem n m) (x : Δ[n]) (u : Δ[m]),
    problem.saddleFunction x u =
      dotProduct (problem.matrix.mulVec x.1) u.1 +
        dotProduct problem.primalLinearTerm.ofLp x.1 +
        dotProduct problem.dualLinearTerm.ofLp u.1)

#check (_root_.SimplexSaddlePointProblem.primalObjective_eq_max_rows :
  ∀ (problem : SimplexSaddlePointProblem n m) (x : Δ[n]),
    problem.primalObjective x =
      dotProduct problem.primalLinearTerm.ofLp x.1 +
        Finset.univ.sup' Finset.univ_nonempty
          (fun j : Fin (m : ℕ) ↦
            dotProduct (problem.matrix j) x.1 + problem.dualLinearTerm.ofLp j))

#check (_root_.SimplexSaddlePointProblem.dualObjective_eq_min_columns :
  ∀ (problem : SimplexSaddlePointProblem n m) (u : Δ[m]),
    problem.dualObjective u =
      dotProduct problem.dualLinearTerm.ofLp u.1 +
        Finset.univ.inf' Finset.univ_nonempty
          (fun i : Fin (n : ℕ) ↦
            dotProduct (problem.matrix.transpose i) u.1 + problem.primalLinearTerm.ofLp i))
