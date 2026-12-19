/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Lemma_7_20
import ReasLib.Optimization.QuasiNewton.Progress

open scoped RelativeScaleTransformNotation

universe u v

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Lemma_7_22.lean
The algorithmic progress identity uses the half-square objective `f̂` and the transformed
subgradient `ĝ[f; x] g`. Their definitions and evaluation formulas are in
`ReasLib.Analysis.Convex.Subdifferential.SquareTransform` and are checked in Lemma 7.20.
The rank-one metric update enters through its `1 - δ` scaling of the squared dual norm.
The algebraic identity applies to any metric index type and any vector type with real scalar
multiplication, using the given squared dual norm family and reciprocal step identity. -/
#check (@_root_.QuasiNewton.relativeScale_progress_identity :
  ∀ {X : Type u} [SMul ℝ X] {Metric : Type v} (dualNormSq : Metric → X → ℝ)
    {Gk GkNext : Metric} {f : X → ℝ} {xk gk : X} {a δ : ℝ},
    δ ≠ 1 →
    dualNormSq GkNext (ĝ[f; xk] gk) =
      (f xk) ^ (2 : ℕ) * dualNormSq GkNext gk →
    dualNormSq GkNext gk = (1 - δ) * dualNormSq Gk gk →
    dualNormSq Gk gk = δ / ((1 - δ) * a) →
    (1 / 2 : ℝ) * a ^ (2 : ℕ) *
        dualNormSq GkNext (ĝ[f; xk] gk) =
      δ * a * f̂ xk)
