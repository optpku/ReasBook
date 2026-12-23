/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Order.Sublevel

universe u v

namespace LevelSetNotation

scoped notation:max "𝓛[" f:arg "](" a:arg ")" => f ⁻¹' Set.Iic a

end LevelSetNotation

open scoped LevelSetNotation

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Definition_1_4_8.lean
Definition 1.4.8: the level set `𝓛[f](a)` is the canonical lower-interval preimage
`f ⁻¹' Set.Iic a`. It consists of the points whose function values are at most `a`.
-/
#check (@_root_.levelSet_eq_setOf : ∀ {E : Type u} {α : Type v} [Preorder α]
    (f : E → α) (a : α), (𝓛[f](a) : Set E) = {x : E | f x ≤ a})

#check (@_root_.mem_levelSet_iff : ∀ {E : Type u} {α : Type v} [Preorder α]
    {f : E → α} {a : α} {x : E}, x ∈ 𝓛[f](a) ↔ f x ≤ a)
