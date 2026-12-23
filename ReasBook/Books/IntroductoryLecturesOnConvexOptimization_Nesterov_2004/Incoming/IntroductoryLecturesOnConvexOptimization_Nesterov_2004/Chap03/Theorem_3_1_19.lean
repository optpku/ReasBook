/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_5_4
import ReasLib.Analysis.Convex.Subdifferential.WithTop

open scoped WithTopConvexAnalysis

universe u

/- Theorem 3.1.19 lies in the same common-subdifferential owner domain as
`Definition_3_1_5` and `Definition_3_1_5_4`.

Relevant owner-style declarations sampled before refinement:
- `IsSubgradientAt` in `Definition_3_1_5`
- `commonRegularSubdifferential` in `Definition_3_1_5_4`
- `mem_commonRegularSubdifferential_iff` in `Definition_3_1_5_4`
- `commonRegularSubdifferentialOn` in `Definition_3_1_5_4`
- `mem_commonRegularSubdifferentialOn_iff` in `Definition_3_1_5_4`
- `mem_subdifferential_coe_real_iff` in `Definition_3_1_5`

Best owner abstraction:
- `commonRegularSubdifferential` on an arbitrary real inner-product space

Primitive data:
- a set `X : Set V`
- a real-valued convex function `f : V → ℝ`
- either a common regular subgradient `g ∈ ∂̂ f(X)` or the nonemptiness of that set

Derived API:
- the affine increment identity induced by a common regular subgradient
- the affine-on-segments consequence when the common regular subdifferential is nonempty

Source/core/bridge triage:
- source-facing: the two textbook consequences of a common regular subgradient
- core/canonical: `commonRegularSubdifferential`
- bridge/view: `commonRegularSubdifferentialOn`

The earlier version fixed the ambient space to `EuclideanSpace ℝ (Fin n)`, but neither statement
uses coordinates, finite indexing, or finite-dimensional structure. Since the owner notion
`commonRegularSubdifferential` already lives on arbitrary real inner-product spaces, the canonical
owner theorems should live there as well, with the textbook Euclidean statement recovered by
specialization. -/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Theorem_3_1_19.lean
Theorem 3.1.19 (2): a common regular subgradient gives the affine increment on `X`. -/
#check (@_root_.eq_add_inner_of_mem_commonRegularSubdifferential :
  ∀ {V : Type u} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]
    {X : Set V} {f : V → ℝ} {g x0 x1 : V},
    g ∈ ∂̂ f(X) → x0 ∈ X → x1 ∈ X → f x1 = f x0 + inner ℝ g (x1 - x0))

/- Theorem 3.1.19 (1): a nonempty common regular subdifferential gives affine interpolation
on segments in a convex set. -/
#check (@_root_.map_segment_eq_of_commonRegularSubdifferential_nonempty :
  ∀ {V : Type u} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]
    {X : Set V} {f : V → ℝ} (hX_convex : Convex ℝ X)
    (hfacet_nonempty : (∂̂ f(X)).Nonempty)
    {x0 x1 : V} (hx0 : x0 ∈ X) (hx1 : x1 ∈ X) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1),
    f ((1 - α) • x0 + α • x1) = (1 - α) * f x0 + α * f x1)
