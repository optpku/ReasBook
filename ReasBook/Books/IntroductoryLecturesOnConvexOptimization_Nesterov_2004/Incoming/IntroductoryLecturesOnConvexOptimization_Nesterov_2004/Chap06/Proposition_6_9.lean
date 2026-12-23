/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Remark_6_1_1

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Proposition_6_9.lean
Proposition 6.9 gives the Euclidean prox radius estimate. For the prox center `x₀`,
comparison point `xStar`, and iterate family `v : ℕ → E`, the squared-distance bound
`‖v j - xStar‖ ^ (2 : ℕ) ≤ 2 * quadraticDistanceTo x₀ xStar` for every `j` implies
`‖v k - xStar‖ ≤ ‖x₀ - xStar‖` for each `k`.

The estimate also appears in Remark 6.1.1. The shared owner in
`ReasLib.Analysis.Seminorm.QuadraticDistance` defines the Euclidean prox term
`d(x) = (1 / 2) ‖x - x₀‖²` as `quadraticDistanceTo x₀ x` and provides the conversion
`two_mul_quadraticDistanceTo` from twice the prox term to the squared distance.
-/
#check (_root_.euclidean_prox_radius_bound :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (x0 xStar : E) (v : ℕ → E)
    (_ : ∀ j : ℕ, ‖v j - xStar‖ ^ (2 : ℕ) ≤ 2 * _root_.quadraticDistanceTo x0 xStar) (k : ℕ),
    ‖v k - xStar‖ ≤ ‖x0 - xStar‖)
