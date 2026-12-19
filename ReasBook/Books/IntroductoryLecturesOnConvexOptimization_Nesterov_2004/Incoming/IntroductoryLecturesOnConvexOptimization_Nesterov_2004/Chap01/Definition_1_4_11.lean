/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Calculus.RightDirectionalDerivative

universe u

/-
Definition 1.4.11 is source-facing in first-order differential calculus over real normed spaces.

Relevant owner-style declarations sampled before refinement:
- `HasDerivWithinAt`
- `HasLineDerivAt`
- `HasLineDerivWithinAt`
- `HasFDerivAt.hasLineDerivAt`

Best owner abstraction:
- the one-variable right derivative
  `HasDerivWithinAt (fun α ↦ f (xBar + α • s)) Δ (Set.Ici (0 : ℝ)) 0`

Primitive data:
- `f`, `xBar`, `s`, and the derivative value `Δ`

Derived API:
- ambient differentiability of `f` at `xBar` gives the line-derivative owner
  `HasLineDerivAt ℝ f (fderiv ℝ f xBar s) xBar s`;
- restricting that ambient derivative at `0` to `Set.Ici 0` yields the textbook one-sided
  directional derivative along the ray.

Source/core/bridge triage:
- source-facing: the right derivative of the directional slice along the ray
  `α ↦ f (xBar + α • s)`
- core/canonical: `HasDerivWithinAt` on that scalar slice over `Set.Ici 0`
- bridge/view: the differentiability bridge through `HasLineDerivAt`

The ambient space is generalized from `ℝⁿ` to an arbitrary real normed space because no Euclidean
coordinates or finite-dimensional structure enter the owner notion or the bridge theorem. The
scalar field remains `ℝ` because the source notion is explicitly the one-sided derivative for
`α ↓ 0` on `Set.Ici 0`.
-/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Definition_1_4_11.lean
Definition 1.4.11: the directional derivative of `f` at `xBar` along `s` is the right
derivative at `0` of the directional slice `α ↦ f (xBar + α • s)`.
The predicate unfolds to the one-variable derivative statement on `Set.Ici 0`. -/
#check (_root_.HasOneSidedDirectionalDerivAt :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E],
    (E → ℝ) → ℝ → E → E → Prop)

#check (_root_.DifferentiableAt.hasOneSidedDirectionalDerivAt :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {xBar s : E} (_ : DifferentiableAt ℝ f xBar),
      HasDerivWithinAt (fun α : ℝ ↦ f (xBar + α • s)) (fderiv ℝ f xBar s) (Set.Ici (0 : ℝ)) 0)
