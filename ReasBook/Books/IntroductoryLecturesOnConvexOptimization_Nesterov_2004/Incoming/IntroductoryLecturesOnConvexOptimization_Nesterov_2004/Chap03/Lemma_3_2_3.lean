/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Convex.StrongConvexity.DirectionalDerivative

universe u

/-
Lemma 3.2.3 lies in the real normed-space strong-convexity / one-sided directional-derivative
domain.

Sampled owner-style declarations:
- mathlib `StrongConvexOn`
- mathlib `strongConvexOn_iff_convex`
- mathlib `ConvexOn.rightDeriv_le_slope_of_mem_interior`
- chapter `StrongConvexOnWith.lower_tangent_quadratic` in `Chap02/Definition_2_14`

Best owner abstraction:
- `StrongConvexOn Q μ f`

Primitive data:
- the ambient real normed space `E`
- the feasible set `Q`, modulus `μ`, objective `f`, and points `x`, `y`

Derived API:
- the affine line slice `t ↦ f (x + t • (y - x))`
- the induced one-dimensional strong-convexity owner on `((lineMap x y) ⁻¹' Q)`
- the quadratic-corrected convex slice on `((lineMap x y) ⁻¹' Q)`, derived through
  `strongConvexOn_iff_convex`
- the lower-support estimate at the right derivative `derivWithin ... (Set.Ici 0) 0`

Source/core/bridge triage:
- source-facing: Lemma 3.2.3, the interior-point quadratic lower-support estimate
- core/canonical: `StrongConvexOn Q μ f`
- bridge/view: the affine line map `lineMap x y : ℝ →ᵃ[ℝ] E`

The source statement is kept, but its owner is the intrinsic theorem of `StrongConvexOn` on an
arbitrary real normed space; the line slice is only the bridge used to apply the canonical
one-variable convex-derivative theorem.
-/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Lemma_3_2_3.lean
Lemma 3.2.3 gives quadratic lower support at an interior point using the right directional
derivative along the line to a feasible point. -/
#check (_root_.StrongConvexOn.firstOrder_derivWithin_of_mem_interior :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : Set E} {μ : ℝ} {f : E → ℝ} (_ : StrongConvexOn Q μ f)
    {x y : E} (_ : x ∈ interior Q) (_ : y ∈ Q),
    f y ≥
      f x +
        derivWithin (fun t : ℝ ↦ f (x + t • (y - x))) (Set.Ici (0 : ℝ)) 0 +
        (μ / 2) * ‖x - y‖ ^ (2 : ℕ))
