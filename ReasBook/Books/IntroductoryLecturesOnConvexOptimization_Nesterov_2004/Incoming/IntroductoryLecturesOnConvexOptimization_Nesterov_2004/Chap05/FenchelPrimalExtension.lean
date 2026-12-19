/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_3
import ReasLib.Analysis.Convex.WithTopFunction

open scoped WithTopConvexAnalysis

universe u

/- Chapter 5 repeatedly extends a real-valued function by `+∞` away from a feasible set.
The construction is independent of the later Fenchel-duality arguments. -/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/FenchelPrimalExtension.lean -/
#check (_root_.fenchelPrimalExtension :
  ∀ {E : Type u} (Q : Set E) (f : E → ℝ), E → WithTop ℝ)

#check (_root_.fenchelPrimalExtension_apply_of_mem :
  ∀ {E : Type u} {Q : Set E} {f : E → ℝ} {x : E} (hx : x ∈ Q),
    fenchelPrimalExtension Q f x = (f x : WithTop ℝ))

#check (_root_.fenchelPrimalExtension_apply_of_not_mem :
  ∀ {E : Type u} {Q : Set E} {f : E → ℝ} {x : E} (hx : x ∉ Q),
    fenchelPrimalExtension Q f x = ⊤)

#check (_root_.mem_dom_fenchelPrimalExtension_iff :
  ∀ {E : Type u} {Q : Set E} {f : E → ℝ} {x : E},
    x ∈ dom (fenchelPrimalExtension Q f) ↔ x ∈ Q)

#check (_root_.dom_fenchelPrimalExtension :
  ∀ {E : Type u} {Q : Set E} {f : E → ℝ}, dom (fenchelPrimalExtension Q f) = Q)

#check (_root_.withTopRealPart_fenchelPrimalExtension_apply_of_mem :
  ∀ {E : Type u} {Q : Set E} {f : E → ℝ} {x : E} (hx : x ∈ Q),
    withTopRealPart (fenchelPrimalExtension Q f) x = f x)
