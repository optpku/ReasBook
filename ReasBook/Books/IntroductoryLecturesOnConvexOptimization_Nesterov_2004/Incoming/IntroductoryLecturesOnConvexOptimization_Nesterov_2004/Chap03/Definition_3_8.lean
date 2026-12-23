/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_2_1
import ReasLib.Analysis.Convex.Conjugate.Primal

open scoped ConvexAnalysis WithTopConvexAnalysis

universe u

/- Definition 3.8: the textbook Fenchel dual is the chapter owner `fenchelDual`, written `φ⋆`. -/
#check (@_root_.fenchelDual :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    (E → WithTop ℝ) → E → EReal)

/- The defining supremum formula is recalled through the canonical companion theorem
`fenchelDual_apply`. -/
#check (@_root_.fenchelDual_apply :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : E → WithTop ℝ) (s : E),
    (φ⋆) s = ⨆ x : E, (inner ℝ s x : EReal) - _root_.withTopToEReal (φ x))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Definition_3_8.lean
The supremum defining the Fenchel dual may be restricted to the effective domain
`dom φ = {x | φ x < ⊤}`. Points with value `φ x = ⊤` contribute `⊥`.
-/
#check (@_root_.fenchelDual_apply_eq_sSup_image_dom :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : E → WithTop ℝ) (s : E),
    (φ⋆) s =
      sSup ((fun x : E ↦ (inner ℝ s x : EReal) - _root_.withTopToEReal (φ x)) '' dom φ))
