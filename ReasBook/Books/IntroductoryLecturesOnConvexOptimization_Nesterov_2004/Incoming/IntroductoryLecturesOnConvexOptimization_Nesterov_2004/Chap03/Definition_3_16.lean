/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_5_4
import ReasLib.Analysis.Convex.Subdifferential.WithTop

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Definition_3_16.lean
Definition 3.16 calls the common regular subdifferential `∂̂ f(X) = ⋂ x ∈ X, ∂ f(x)`
the epigraph facet of a nonempty closed convex set `X ⊆ dom f` with respect to `f`.
The intersection is defined for every set `X` and every extended-real-valued function
`f` on a real inner-product space. -/
#check (@_root_.commonRegularSubdifferential :
  ∀ {V : Type u} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V],
    (V → WithTop ℝ) → Set V → Set V)

/- Membership in the epigraph facet means belonging to every pointwise subdifferential
`∂ f(x)` for `x ∈ X`. -/
#check (@_root_.mem_commonRegularSubdifferential_iff :
  ∀ {V : Type u} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f : V → WithTop ℝ} {X : Set V} {g : V},
    g ∈ commonRegularSubdifferential f X ↔
      ∀ x ∈ X, g ∈ WithTopConvexAnalysis.subdifferential f x)
