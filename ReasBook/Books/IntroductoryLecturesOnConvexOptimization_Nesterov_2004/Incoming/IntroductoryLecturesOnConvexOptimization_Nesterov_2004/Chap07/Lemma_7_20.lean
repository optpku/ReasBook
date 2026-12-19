/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Definition_7_81
import ReasLib.Analysis.Convex.Subdifferential.SquareTransform

open scoped RelativeScaleTransformNotation

universe u

/- The relative-scale transform uses the half-square objective `f̂` and the scaled
subgradient vector `ĝ[f; x] g`. The objective can be defined on any type, and the
vector transform only requires real scalar multiplication. -/
#check (@_root_.relativeScaleTransformedObjective :
  ∀ {X : Type u}, (X → ℝ) → X → ℝ)

#check (@_root_.relativeScaleTransformedObjective_apply :
  ∀ {X : Type u} (f : X → ℝ) (x : X), f̂ x = (1 / 2 : ℝ) * (f x) ^ 2)

#check (@_root_.relativeScaleTransformedSubgradient :
  ∀ {V : Type u} [SMul ℝ V], (V → ℝ) → V → V → V)

#check (@_root_.relativeScaleTransformedSubgradient_def :
  ∀ {V : Type u} [SMul ℝ V] (f : V → ℝ) (x g : V), ĝ[f; x] g = f x • g)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Lemma_7_20.lean
For two points in Q and a whole-space subgradient at the first point,
the subgradient inequality and strict positivity from Definition 7.81 bound the
affine support value between `-f y` and `f y`. Comparing the squares gives the
nonlinear lower-support estimate for the relative-scale transformed objective. -/
#check (@_root_.StrictlyPositiveOn.relativeScale_lower_support :
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {Q : Set V} {f : V → ℝ}, StrictlyPositiveOn Q f →
    ∀ {x y g : V}, x ∈ Q → y ∈ Q → g ∈ subdifferentialWithin Set.univ f x →
      f̂ y ≥ f̂ x + inner ℝ (ĝ[f; x] g) (y - x) +
        (1 / 2 : ℝ) * (inner ℝ g (y - x)) ^ 2)
