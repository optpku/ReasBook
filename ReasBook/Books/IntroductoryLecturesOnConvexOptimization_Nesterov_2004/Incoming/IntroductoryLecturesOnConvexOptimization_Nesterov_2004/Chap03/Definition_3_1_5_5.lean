/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Set.Lattice

universe u v

open Set

section

variable {α : Type u} {β : Type v}
variable (S : α → Set β) (X : Set α) (y : β)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Definition_3_1_5_5.lean
Definition 3.1.5.5: for a set-valued map `S` and a set `X`, the common-value set
`\hat{\mathcal S}(X)` is the bounded intersection `⋂ x ∈ X, S x`. -/
#check (_root_.Set.biInter : (α → Set β) → Set α → Set β)

/- Membership in the common-value set is equivalent to belonging to every value `S x`
with `x ∈ X`. -/
#check (_root_.Set.mem_iInter₂ (x := y) (κ := fun x : α => x ∈ X) (s := fun x _ => S x) :
  y ∈ Set.biInter S X ↔ ∀ x ∈ X, y ∈ S x)

end
