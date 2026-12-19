/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_5
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Lemma_7_20
import ReasLib.Analysis.Convex.Subdifferential.SquareTransform

open scoped RelativeScaleTransformNotation

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Definition_7_86.lean
For a real-valued objective `f` on a real inner-product space, the relative-scale transform
uses the half-square objective `f̂` and the scaled subgradient vector `ĝ[f; x] g = f x • g`.
If `g` supports `f` at `x` and `f x ≥ 0`, multiply the original support gap at each `y`
by `f x` and add the nonnegative remainder `(1 / 2) * (f y - f x)^2`. Their sum is the
support gap for the half-square objective with the scaled vector. -/
#check (@_root_.IsSubgradientAt.halfSquare :
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f : V → ℝ} {x g : V},
    IsSubgradientAt (fun y ↦ (f y : WithTop ℝ)) x g → 0 ≤ f x →
      IsSubgradientAt (fun y ↦ (f̂ y : WithTop ℝ)) x (ĝ[f; x] g))

/- Lemma 7.20 uses the same transforms. The objective is defined on any type, and the
vector transform only requires real scalar multiplication. -/
#check (@_root_.relativeScaleTransformedSubgradient :
  ∀ {V : Type u} [SMul ℝ V], (V → ℝ) → V → V → V)

#check (@_root_.relativeScaleTransformedSubgradient_def :
  ∀ {V : Type u} [SMul ℝ V] (f : V → ℝ) (x g : V), ĝ[f; x] g = f x • g)

#check (@_root_.relativeScaleTransformedObjective :
  ∀ {X : Type u}, (X → ℝ) → X → ℝ)

#check (@_root_.relativeScaleTransformedObjective_apply :
  ∀ {X : Type u} (f : X → ℝ) (x : X), f̂ x = (1 / 2 : ℝ) * (f x) ^ 2)
