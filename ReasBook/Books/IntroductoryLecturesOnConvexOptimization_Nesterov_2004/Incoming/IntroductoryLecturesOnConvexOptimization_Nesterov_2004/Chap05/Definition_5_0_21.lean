/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Convex.SelfConcordantAuxiliary

/- Definition 5.0.21 lies in the Chapter 5 one-variable self-concordant auxiliary-function
domain.

Sampled owner-style declarations:
* `HasDerivAt` / `HasStrictDerivAt` in mathlib, the standard one-variable calculus owners behind
  the explicit derivative formulas used downstream;
* `Set.Ioi` and `Set.Iio`, the canonical interval owners for the natural domains `(-1, ∞)` and
  `(-∞, 1)`;
* `Function.invFun` in mathlib, the canonical inverse-function owner later reused for `ω` in
  `Theorem_5_2_4`;
* the adjacent chapter files `Lemma_5_1_4` and `Lemma_5_1_5`, which already treat `ω`, `ω_*`,
  `ω'`, and `ω'_*` as the owner-level Chapter 5 vocabulary.

Source/core/bridge triage:
* source-facing: the four Chapter 5 auxiliary scalar functions `ω`, `ω_*`, `ω'`, and `ω'_*`;
* core/canonical: those owners as maps on their intrinsic interval domains;
* bridge/view: the canonical subtype arguments `selfConcordantOmegaArg`,
  `selfConcordantOmegaStarArg`, and the owner-level evaluation lemmas.

Primitive data:
* the owner functions `ω` and `ω_*`.

Derived API:
* the derivative/inverse branches `ω'` and `ω'_*`;
* the canonical scaled-domain arguments for evaluating `ω` and `ω_*`;
* owner-level `[simp]` evaluation lemmas on the actual subtype domains.

This refinement keeps the Chapter 5 owners unchanged and trims only the duplicate scalar
specializations that were recoverable from the subtype-level evaluation lemmas by ordinary
elaboration. -/

open scoped SelfConcordantAuxiliaryFunction

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Definition_5_0_21.lean
Definition 5.0.21 (1). The auxiliary function `ω(t) = t - log (1 + t)` on `(-1, ∞)`. -/
#check (_root_.selfConcordantOmega : Set.Ioi (-1 : ℝ) → ℝ)

/- Definition 5.0.21 (2). The auxiliary function `ω_*(τ) = -τ - log (1 - τ)` on `(-∞, 1)`. -/
#check (_root_.selfConcordantOmegaStar : Set.Iio (1 : ℝ) → ℝ)

#check (_root_.selfConcordantOmegaDeriv : Set.Ioi (-1 : ℝ) → ℝ)

#check (_root_.selfConcordantOmegaPrimeStar : Set.Iio (1 : ℝ) → ℝ)

#check (@_root_.mf_mul_lt_one_of_lt_inv :
  ∀ {Mf : NNReal} {r : ℝ}, r < 1 / (Mf : ℝ) → (Mf : ℝ) * r < 1)

#check (@_root_.neg_one_lt_mf_mul_of_nonneg :
  ∀ {Mf : NNReal} {r : ℝ}, 0 ≤ r → -1 < (Mf : ℝ) * r)

#check (_root_.selfConcordantOmegaArg :
  ∀ (Mf : NNReal) (r : ℝ), -1 < (Mf : ℝ) * r → Set.Ioi (-1 : ℝ))

#check (_root_.coe_selfConcordantOmegaArg :
  ∀ (Mf : NNReal) (r : ℝ) (hr : -1 < (Mf : ℝ) * r),
    ↑(selfConcordantOmegaArg Mf r hr) = (Mf : ℝ) * r)

#check (_root_.selfConcordantOmegaOneHalfArg : Set.Ioi (-1 : ℝ))

#check (_root_.coe_selfConcordantOmegaOneHalfArg :
  ↑selfConcordantOmegaOneHalfArg = (1 / 2 : ℝ))

#check (_root_.selfConcordantOmegaAtOneHalf : ℝ)

#check (_root_.selfConcordantOmegaStarArg :
  ∀ (Mf : NNReal) (r : ℝ), (Mf : ℝ) * r < 1 → Set.Iio (1 : ℝ))

#check (_root_.coe_selfConcordantOmegaStarArg :
  ∀ (Mf : NNReal) (r : ℝ) (hr : (Mf : ℝ) * r < 1),
    ↑(selfConcordantOmegaStarArg Mf r hr) = (Mf : ℝ) * r)

#check (_root_.selfConcordantOmega_apply :
  ∀ (t : Set.Ioi (-1 : ℝ)), ω t = t - Real.log (1 + t))

#check (_root_.selfConcordantOmegaStar_apply :
  ∀ (τ : Set.Iio (1 : ℝ)), ω_* τ = -τ - Real.log (1 - τ))

#check (_root_.selfConcordantOmegaDeriv_apply :
  ∀ (t : Set.Ioi (-1 : ℝ)), ω' t = t / (1 + t))

#check (_root_.selfConcordantOmegaPrimeStar_apply :
  ∀ (τ : Set.Iio (1 : ℝ)), ω'_* τ = τ / (1 - τ))
