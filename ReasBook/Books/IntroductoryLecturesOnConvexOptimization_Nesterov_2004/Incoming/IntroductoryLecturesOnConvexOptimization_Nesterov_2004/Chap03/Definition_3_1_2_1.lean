/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_3
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Definition_6_1
import ReasLib.Analysis.Convex.Conjugate.Primal

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Definition_3_1_2_1.lean
Definition 3.1.2.1 takes the Fenchel dual of an `ℝ ∪ {+∞}`-valued function
`f` on a real inner-product space. It embeds the values of `f` into `EReal`
and evaluates the algebraic Fenchel conjugate at the functional `innerₗ E s`,
which sends `x` to `inner ℝ s x`. The textbook `ℝⁿ` statement is the
specialization `E = EuclideanSpace ℝ (Fin n)`. The notation `f⋆` is available
in the `ConvexAnalysis` scope, and `fenchelDual_apply` gives its defining
supremum formula.
-/
#check (@_root_.fenchelDual :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    (E → WithTop ℝ) → E → EReal)

#check (@_root_.fenchelDual_apply :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → WithTop ℝ) (s : E),
    _root_.fenchelDual f s = ⨆ x : E, (inner ℝ s x : EReal) - _root_.withTopToEReal (f x))
