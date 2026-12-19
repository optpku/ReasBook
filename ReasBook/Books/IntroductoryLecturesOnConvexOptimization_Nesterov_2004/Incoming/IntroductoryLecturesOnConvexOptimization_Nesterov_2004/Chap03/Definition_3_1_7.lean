/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Convex.Homogeneity

universe u v

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Definition_3_1_7.lean
Definition 3.1.7 defines positive homogeneity of real degree `p` for a function `f` on a cone
`s`. The field `smul_mem` gives closure under nonnegative scalars, and `map_smul` gives the
scaling law with factor `Real.rpow (τ : ℝ) p` for every `τ : NNReal`. The cone can be viewed as
a `SubMulAction NNReal E`, with closure expressed by `SMulMemClass.smul_mem`.
Theorem 3.1.21 uses `IsPositivelyHomogeneousOn p (dom f) (withTopRealPart f)`.
-/
#check (@_root_.IsPositivelyHomogeneousOn.{u, v} :
  ∀ {E : Type u} {F : Type v} [SMul NNReal E] [SMul ℝ F],
    ℝ → Set E → (E → F) → Prop)
