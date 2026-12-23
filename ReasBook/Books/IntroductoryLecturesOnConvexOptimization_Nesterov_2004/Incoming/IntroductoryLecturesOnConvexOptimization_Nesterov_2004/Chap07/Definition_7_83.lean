/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Definition_7_81

noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (Q : Set E) (f : E → ℝ)

set_option linter.hashCommand false in
/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Definition_7_83.lean
Definition 7.83: a real-valued function is strictly positive on a closed convex set `Q` when
`Q` is closed and convex, `f` is convex on the whole ambient space, and `f` is strictly positive
on `Q` in the sense of Definition 7.81. The lemma `StrictlyPositiveOn.inequality` gives the
defining inequality for points of `Q` and a whole-space subgradient at the first point. -/
#check (_root_.And (IsClosed Q)
  (Convex ℝ Q ∧ ConvexOn ℝ Set.univ f ∧ StrictlyPositiveOn Q f) : Prop)

end
