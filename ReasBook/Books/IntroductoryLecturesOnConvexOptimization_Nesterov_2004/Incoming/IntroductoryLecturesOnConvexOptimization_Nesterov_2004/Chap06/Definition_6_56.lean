/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Definition_6_55
import ReasLib.Analysis.Convex.Conjugate.RestrictedDual

noncomputable section

open scoped WithTopConvexAnalysis

universe u

/- Definition 6.56 lies in the chapter's scaled restricted-duality / `WithTop`-valued
convex-analysis domain.

Sampled owner-style declarations:
- `dom` in `Chap03/Definition_3_3`, the chapter owner for the finite-value domain of a
  `WithTop ℝ`-valued function;
- `restrictedDualFunction`, checked in `Chap06/Definition_6_55`, gives the restricted
  dual supremum with a feasible base point;
- `AffineMap.lineMap`, the canonical affine owner for textbook contractions
  `(1 - τ) • xBar + τ • x`.

Best owner abstraction:
- source-facing: `scaledRestrictedDualFunction`;
- core/canonical: `restrictedDualFunction` on the contracted feasible set;
- bridge/view: the evaluation theorem `scaledRestrictedDualFunction_apply`.

Primitive data:
- the feasible set `Q : Set E`;
- the extended-real-valued function `F : E → WithTop ℝ`;
- the feasible base point `xBar : ↥(Q ∩ dom F)`;
- the scaling parameter `τ : ℝ`.

Derived API:
- `scaledRestrictedDualFunction`;
- the atomic evaluation theorem for that owner.

The scaled restricted dual function applies the shared `restrictedDualFunction` to the affine image
`((fun y ↦ AffineMap.lineMap xBar y τ) '' Q)` and takes the original feasible finite base point
`xBar ∈ Q ∩ dom F` as input.
-/

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

variable [TopologicalSpace E]

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Definition_6_56.lean
Definition 6.56 takes the restricted dual function of `F` over the affine image
`{(1 - τ) • xBar + τ • x | x ∈ Q}`, with the same feasible base point `xBar ∈ Q ∩ dom F`.
At `s`, it is the supremum of the affine gap `s (xBar - y) + F(xBar) - F(y)` over points
`y ∈ dom F` of that image. It equals the textbook maximum when the gap attains one.
-/
#check (_root_.scaledRestrictedDualFunction :
  ∀ (Q : Set E) (F : E → WithTop ℝ) (xBar : ↥(Q ∩ dom F)) (τ : ℝ), StrongDual ℝ E → WithTop ℝ)

#check (_root_.scaledRestrictedDualFunction_apply :
  ∀ (Q : Set E) (F : E → WithTop ℝ) (xBar : ↥(Q ∩ dom F)) (τ : ℝ) (s : StrongDual ℝ E),
    _root_.scaledRestrictedDualFunction Q F xBar τ s =
      sSup (Set.range fun y : ↥(((fun z ↦ AffineMap.lineMap (xBar : E) z τ) '' Q) ∩ dom F) ↦
        ((_root_.restrictedDualMaximand F ⟨xBar, xBar.2.2⟩ s ⟨y, y.2.2⟩ : ℝ) : WithTop ℝ)))

end
