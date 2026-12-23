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
variable (𝒮 : α → Set β) (X : Set α) (y : β)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Definition_3_17.lean
Definition 3.17 (Intersection of images of a set-valued mapping): the common-value set of
all images `𝒮 x` with `x ∈ X`. -/
#check (_root_.Set.biInter : (α → Set β) → Set α → Set β)

/- Membership in the intersection of images means belonging to every
image indexed by `X`. -/
#check (_root_.Set.mem_iInter₂ (x := y) (κ := fun x : α => x ∈ X) (s := fun x _ => 𝒮 x) :
  y ∈ Set.biInter 𝒮 X ↔ ∀ x ∈ X, y ∈ 𝒮 x)

end
