/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Convex.Affine

open scoped RealInnerProductSpace

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Example_2_1_1_1.lean
Example 2.1.1.1. Every function of the form `x ↦ α + ⟪a, x⟫` on a real inner product space is
convex on a convex set. The textbook statement on `ℝⁿ` is the Euclidean specialization.
The offset and the fixed-vector inner product form an affine map. Precomposing the convex
identity on the real line with this map gives whole-space convexity, which restricts to the
given convex set. -/
#check (_root_.convexOn_const_add_inner :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Set E) (hs : Convex ℝ s) (alpha : ℝ) (a : E),
    ConvexOn ℝ s (fun x ↦ alpha + ⟪a, x⟫))
