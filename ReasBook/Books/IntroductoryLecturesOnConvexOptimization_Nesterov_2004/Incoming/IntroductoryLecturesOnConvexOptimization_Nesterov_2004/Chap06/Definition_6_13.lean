/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Definition_6_11
import ReasLib.Analysis.InnerProductSpace.StdSimplex
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Remark_6_1_1

open scoped BigOperators
open scoped StandardSimplex

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Definition_6_13.lean
The Euclidean prox choice on `Δ[n]` restricts the quadratic centered at the uniform
barycenter `(1 / n, ..., 1 / n)`. The inverse coordinate equivalence sends a simplex
point to Euclidean space, where the quadratic uses the ℓ₂ norm.
-/
#check (_root_.EuclideanSpace.stdSimplexQuadraticProx : (n : ℕ+) → Δ[n] → ℝ)

#check (_root_.EuclideanSpace.stdSimplexBarycenter_apply :
  ∀ (n : ℕ+) (i : Fin n), (EuclideanSpace.stdSimplexBarycenter n).ofLp i = (1 : ℝ) / n)

#check (_root_.EuclideanSpace.stdSimplexQuadraticProx_apply :
  ∀ (n : ℕ+) (x : Δ[n]), EuclideanSpace.stdSimplexQuadraticProx n x =
    (1 / 2 : ℝ) * ∑ i : Fin n, (x i - (1 : ℝ) / n) ^ (2 : ℕ))
