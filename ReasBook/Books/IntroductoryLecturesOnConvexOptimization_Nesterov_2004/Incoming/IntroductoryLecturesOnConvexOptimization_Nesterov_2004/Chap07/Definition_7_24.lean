/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Definition_7_11
import ReasLib.Analysis.Convex.SupportFunction.Compact

open scoped SupportFunction

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Definition_7_24.lean
The real-valued support function of a convex body `C` sends each direction `x` to
`max_{s ∈ C} ⟪s, x⟫`. It is the real projection of the extended-real support
function `ξ[C]`. Compactness and nonemptiness give attainment, so this maximum
equals the supremum of the real pairing values. The textbook `ℝⁿ` statement
is the specialization `E = EuclideanSpace ℝ (Fin n)`.
-/
#check (@_root_.ConvexBody.supportFunctionReal :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E], ConvexBody E → E → ℝ)

#check (@_root_.ConvexBody.supportFunctionReal_apply :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (C : ConvexBody E) (x : E),
    C.supportFunctionReal x = (ξ[(C : Set E)] x).toReal)

#check (@_root_.ConvexBody.exists_isMaxOn_inner :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (C : ConvexBody E) (x : E),
    ∃ s ∈ (C : Set E), IsMaxOn (fun t : E ↦ inner ℝ t x) (C : Set E) s)

#check (@_root_.ConvexBody.supportFunctionReal_eq_sSup_inner :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (C : ConvexBody E) (x : E),
    C.supportFunctionReal x = sSup ((fun s : E ↦ inner ℝ s x) '' (C : Set E)))
