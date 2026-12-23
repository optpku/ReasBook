/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_3
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_7
import ReasLib.Analysis.Convex.Gauge

open scoped MinkowskiFunctional WithTopConvexAnalysis

universe u

#check (_root_.minkowskiFunctional :
  ∀ {F : Type u} [SMul ℝ F], Set F → F → WithTop ℝ)

#check (_root_.minkowskiFunctional_eq_gauge :
  ∀ {F : Type u} [AddCommGroup F] [Module ℝ F] {Q : Set F} {x : F},
    x ∈ dom (ψ[Q]) → ψ[Q] x = (gauge Q x : WithTop ℝ))

#check (_root_.dom_minkowskiFunctional_eq_univ_of_zero_mem_interior :
  ∀ {E : Type u} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E] [ContinuousSMul ℝ E]
    {Q : Set E}, (0 : E) ∈ interior Q → dom (ψ[Q]) = Set.univ)

#check (_root_.minkowskiFunctional_eq_gauge_of_zero_mem_interior :
  ∀ {E : Type u} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E] [ContinuousSMul ℝ E]
    {Q : Set E}, (0 : E) ∈ interior Q → ∀ x : E, ψ[Q] x = (gauge Q x : WithTop ℝ))

#check (_root_.gauge_posHom_and_convexOn_univ_of_convex_zero_mem_interior :
  ∀ {E : Type u} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E] [ContinuousSMul ℝ E]
    {Q : Set E}, Convex ℝ Q → (0 : E) ∈ interior Q →
      IsPositivelyHomogeneousOn 1 Set.univ (gauge Q) ∧ ConvexOn ℝ Set.univ (gauge Q))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Remark_3_1_2_1.lean
Remark 3.1.2.1. In the bounded closed Euclidean case, the Minkowski functional
of a convex set containing zero in its interior is positively homogeneous of
degree one and convex. Convexity and an interior origin suffice in the
ambient real topological vector space. The interior hypothesis gives
absorbency and hence finiteness everywhere, where the Minkowski functional
agrees with the real gauge. The gauge scaling and subadditivity laws give
the asserted homogeneity and convexity of its real representative.
-/
#check (_root_.minkowskiFunctional_posHom_and_convexOn_univ_of_convex_zero_mem_interior :
  ∀ {E : Type u} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E] [ContinuousSMul ℝ E]
    {Q : Set E}, Convex ℝ Q → (0 : E) ∈ interior Q →
      IsPositivelyHomogeneousOn 1 Set.univ (withTopRealPart (ψ[Q])) ∧
        ConvexOn ℝ Set.univ (withTopRealPart (ψ[Q])))
