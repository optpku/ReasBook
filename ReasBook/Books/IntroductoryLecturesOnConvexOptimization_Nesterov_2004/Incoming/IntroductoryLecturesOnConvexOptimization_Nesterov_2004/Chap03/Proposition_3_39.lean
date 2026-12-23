/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Convex.UniformConvexity

universe u

/- The pointwise maximum of two uniformly convex functions on the same set with the same modulus
is uniformly convex on that set with that modulus. -/
#check (_root_.UniformConvexOn.sup :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : Set E} {φ : ℝ → ℝ} {f₁ f₂ : E → ℝ}
    (hf₁ : UniformConvexOn Q φ f₁) (hf₂ : UniformConvexOn Q φ f₂),
    UniformConvexOn Q φ (f₁ ⊔ f₂))

/- Proposition 3.39 lies in the strong-convexity closure domain.

Sampled owner-style declarations:
- mathlib `UniformConvexOn`
- mathlib `UniformConvexOn.mono`
- mathlib `StrongConvexOn.mono`
- mathlib `ConvexOn.sup`

Best owner abstraction:
- core/canonical closure rule: `UniformConvexOn.sup`
- source-facing specialization: `StrongConvexOn Q μ f`

Primitive data:
- the common feasible set `Q`
- the owner hypotheses `hf₁ : StrongConvexOn Q μ₁ f₁` and `hf₂ : StrongConvexOn Q μ₂ f₂`
- the common weakened modulus `min μ₁ μ₂`

Derived API:
- strong convexity of the pointwise supremum with modulus `min μ₁ μ₂`

Source/core/bridge triage:
- core/canonical: the owner-level equal-modulus closure theorem `UniformConvexOn.sup`
- source-facing: Proposition 3.39 as the quadratic-modulus specialization in the
  `StrongConvexOn` namespace
- bridge/view: weaken both moduli to `min μ₁ μ₂` via `StrongConvexOn.mono` before applying the
  canonical uniform-convexity theorem
-/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Proposition_3_39.lean
Proposition 3.39: the pointwise maximum of two strongly convex functions on the same feasible
set is strongly convex with parameter `min μ₁ μ₂`. -/
#check (_root_.StrongConvexOn.sup :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : Set E} {f₁ f₂ : E → ℝ} {μ₁ μ₂ : ℝ}
    (hf₁ : StrongConvexOn Q μ₁ f₁) (hf₂ : StrongConvexOn Q μ₂ f₂),
    StrongConvexOn Q (min μ₁ μ₂) (f₁ ⊔ f₂))
