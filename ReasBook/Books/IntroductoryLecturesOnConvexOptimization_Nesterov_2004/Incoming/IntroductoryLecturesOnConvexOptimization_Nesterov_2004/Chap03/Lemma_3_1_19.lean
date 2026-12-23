/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Lemma_3_1_18
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_7
import ReasLib.Analysis.Calculus.LineDeriv.LocalExtr

open scoped Pointwise Topology

universe u

#check (_root_.IsLocalMinOn.lineDerivWithin_nonneg_of_eventually_feasible :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : Set E} {f : E → ℝ} {xStar d : E}
    (_hxStar : xStar ∈ Q)
    (_hmin : IsLocalMinOn f Q xStar)
    (_hd : ∀ᶠ β : ℝ in 𝓝[>] (0 : ℝ), xStar + β • d ∈ Q)
    (_hline : LineDifferentiableWithinAt ℝ f Q xStar d),
    0 ≤ lineDerivWithin ℝ f Q xStar d)

#check (_root_.IsLocalMinOn.lineDerivWithin_sub_nonneg :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : Set E} {f : E → ℝ} {xStar x : E}
    (_hxStar : xStar ∈ Q) (_hQ_convex : Convex ℝ Q) (_hmin : IsLocalMinOn f Q xStar)
    (_hline :
      ∀ (d : E) (_hd : ∀ᶠ β : ℝ in 𝓝[>] (0 : ℝ), xStar + β • d ∈ Q),
        LineDifferentiableWithinAt ℝ f Q xStar d)
    (_hx : x ∈ Q),
    0 ≤ lineDerivWithin ℝ f Q xStar (x - xStar))

#check (_root_.IsLocalMinOn.lineDerivWithin_nonneg_of_mem_pointedConeHull_vsub_singleton :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : Set E} {f : E → ℝ} {xStar p : E}
    (_hxStar : xStar ∈ Q) (_hQ_convex : Convex ℝ Q) (_hmin : IsLocalMinOn f Q xStar)
    (_hline_hom : IsPositivelyHomogeneousOn 1 Set.univ (lineDerivWithin ℝ f Q xStar))
    (_hline :
      ∀ (d : E) (_hd : ∀ᶠ β : ℝ in 𝓝[>] (0 : ℝ), xStar + β • d ∈ Q),
        LineDifferentiableWithinAt ℝ f Q xStar d)
    (_hp : p ∈ PointedCone.hull ℝ (Q -ᵥ ({xStar} : Set E))),
    0 ≤ lineDerivWithin ℝ f Q xStar p)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Lemma_3_1_19.lean
Lemma 3.1.19. At a local minimizer on a convex feasible set, the intrinsic within-set directional
derivative is nonnegative on the positive tangent cone under the continuity, positive homogeneity,
and directional differentiability assumptions below. The textbook ℝⁿ statement specializes
`E` to `EuclideanSpace ℝ (Fin n)`.

Local optimality makes the sufficiently small forward difference quotients nonnegative on each
eventually feasible ray. Convexity gives such rays along feasible displacements, and degree-one
positive homogeneity extends the inequality to their pointed cone hull. The positive tangent cone
is the closure of that hull, so continuity in the direction gives the tangent-cone inequality.
The derivative map is `lineDerivWithin ℝ f Q xStar`, with the scalar derivative witness supplied
by `LineDifferentiableWithinAt.hasLineDerivWithinAt`.
-/
#check (_root_.IsLocalMinOn.lineDerivWithin_nonneg_of_mem_posTangentConeAt :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : Set E} {f : E → ℝ} {xStar : E}
    (_hxStar : xStar ∈ Q) (_hQ_convex : Convex ℝ Q) (_hmin : IsLocalMinOn f Q xStar)
    (_hline_cont : Continuous (lineDerivWithin ℝ f Q xStar))
    (_hline_hom : IsPositivelyHomogeneousOn 1 Set.univ (lineDerivWithin ℝ f Q xStar))
    (_hline :
      ∀ (d : E) (_hd : ∀ᶠ β : ℝ in 𝓝[>] (0 : ℝ), xStar + β • d ∈ Q),
        LineDifferentiableWithinAt ℝ f Q xStar d)
    (p : E) (_hp : p ∈ posTangentConeAt Q xStar),
    0 ≤ lineDerivWithin ℝ f Q xStar p)
