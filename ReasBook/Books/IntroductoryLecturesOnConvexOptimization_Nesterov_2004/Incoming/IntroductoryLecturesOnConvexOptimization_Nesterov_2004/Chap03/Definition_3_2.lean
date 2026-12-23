/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_1_2
import ReasLib.Analysis.Convex.EffectiveDomain

open scoped ConvexAnalysis

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Definition_3_2.lean
The finite-value domain consists of points where the function takes neither infinite value.
The standing assumption is that this domain is nonempty. -/
#check (_root_.finite_domain : ∀ {X : Type _}, (X → EReal) → Set X)

#check (_root_.finite_domain_nonempty_iff : ∀ {X : Type _} {f : X → EReal},
  (finite_domain f).Nonempty ↔ ∃ x, f x ≠ ⊤ ∧ f x ≠ ⊥)

section

variable {X : Type _} (f : X → EReal)

#check (dom f).Nonempty

end
