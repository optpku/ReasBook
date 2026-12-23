/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_7
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_23
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Lemma_3_1_18
import ReasLib.Analysis.Calculus.LineDeriv.LocalExtr

open scoped Pointwise TangentCone Topology

universe u

/- The global constrained optimality condition proceeds from eventually feasible positive rays
to feasible displacements in a convex set, then to their pointed cone hull by positive
homogeneity. Continuity of the within-set line derivative as a function of direction extends
nonnegativity to the closure of the hull, which is the positive tangent cone. -/

#check (_root_.IsMinOn.lineDerivWithin_nonneg_of_eventually_feasible :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : Set E} {f : E → ℝ} {xStar d : E}
    (hmin : IsMinOn f Q xStar)
    (hd : ∀ᶠ β : ℝ in 𝓝[>] (0 : ℝ), xStar + β • d ∈ Q)
    (hline : LineDifferentiableWithinAt ℝ f Q xStar d),
    0 ≤ lineDerivWithin ℝ f Q xStar d)

#check (_root_.IsMinOn.lineDerivWithin_sub_nonneg :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : Set E} {f : E → ℝ} {xStar x : E}
    (hxStar : xStar ∈ Q) (hQ_convex : Convex ℝ Q) (hmin : IsMinOn f Q xStar)
    (hline :
      ∀ d : E,
        (∀ᶠ β : ℝ in 𝓝[>] (0 : ℝ), xStar + β • d ∈ Q) →
          LineDifferentiableWithinAt ℝ f Q xStar d)
    (hx : x ∈ Q),
    0 ≤ lineDerivWithin ℝ f Q xStar (x - xStar))

#check (_root_.IsMinOn.lineDerivWithin_nonneg_of_mem_pointedConeHull_vsub_singleton :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : Set E} {f : E → ℝ} {xStar p : E}
    (hxStar : xStar ∈ Q) (hQ_convex : Convex ℝ Q) (hmin : IsMinOn f Q xStar)
    (hline_hom : IsPositivelyHomogeneousOn 1 Set.univ (lineDerivWithin ℝ f Q xStar))
    (hline :
      ∀ d : E,
        (∀ᶠ β : ℝ in 𝓝[>] (0 : ℝ), xStar + β • d ∈ Q) →
          LineDifferentiableWithinAt ℝ f Q xStar d)
    (hp : p ∈ PointedCone.hull ℝ (Q -ᵥ ({xStar} : Set E))),
    0 ≤ lineDerivWithin ℝ f Q xStar p)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Lemma_3_19.lean
Lemma 3.19 states nonnegativity of the intrinsic within-set directional derivative at a
global minimizer on the positive tangent cone `𝒯[Q] xStar` of the convex feasible set `Q`.
The scalar slice along a feasible ray uses the global-to-local implication
`IsMinOn.localize` and the one-sided Fermat rule. -/
#check (_root_.IsMinOn.lineDerivWithin_nonneg_of_mem_posTangentConeAt :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : Set E} {f : E → ℝ} {xStar : E}
    (hxStar : xStar ∈ Q) (hQ_convex : Convex ℝ Q) (hmin : IsMinOn f Q xStar)
    (hline_cont : Continuous (lineDerivWithin ℝ f Q xStar))
    (hline_hom : IsPositivelyHomogeneousOn 1 Set.univ (lineDerivWithin ℝ f Q xStar))
    (hline :
      ∀ d : E,
        (∀ᶠ β : ℝ in 𝓝[>] (0 : ℝ), xStar + β • d ∈ Q) →
          LineDifferentiableWithinAt ℝ f Q xStar d)
    (p : E) (hp : p ∈ 𝒯[Q] xStar),
    0 ≤ lineDerivWithin ℝ f Q xStar p)
