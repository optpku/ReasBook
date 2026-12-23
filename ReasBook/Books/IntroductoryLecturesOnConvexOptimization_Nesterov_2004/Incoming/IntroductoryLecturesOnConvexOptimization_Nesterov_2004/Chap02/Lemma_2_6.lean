/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Definition_2_14

universe u

/-
Strong convexity on convex subsets of `ℝⁿ` with respect to an explicit seminorm is an
instance of `StrongConvexOnWith p μ Q f` on a real module. The predicate and its
weighted-sum theorem live in `ReasLib.Analysis.Convex.StrongConvex.Seminorm` and are
available through `Definition_2_14`. The same theorem applies to Euclidean specializations.
Related mathlib results are `UniformConvexOn.add` and `ConvexOn.smul`.
 -/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Lemma_2_6.lean
Lemma 2.6. A nonnegative weighted sum of functions strongly convex with respect to the
same seminorm is strongly convex on the intersection of their domains when the weighted
sum of their moduli is positive. That sum is the modulus of the resulting function.
-/
#check (@_root_.StrongConvexOnWith.nonneg_combo_inter :
  ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] {p : Seminorm ℝ E}
    {Q₁ Q₂ : Set E} {f₁ f₂ : E → ℝ} {μ₁ μ₂ α β : ℝ},
    StrongConvexOnWith p μ₁ Q₁ f₁ → StrongConvexOnWith p μ₂ Q₂ f₂ →
    0 ≤ α → 0 ≤ β → 0 < α * μ₁ + β * μ₂ →
    StrongConvexOnWith p (α * μ₁ + β * μ₂) (Q₁ ∩ Q₂) (α • f₁ + β • f₂))
