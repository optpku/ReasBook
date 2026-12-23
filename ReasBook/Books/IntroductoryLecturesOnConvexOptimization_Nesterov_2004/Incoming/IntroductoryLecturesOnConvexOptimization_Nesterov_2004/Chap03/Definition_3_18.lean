/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_9
import ReasLib.Analysis.Convex.PolarSet

universe u

open scoped SupportFunction

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Definition_3_18.lean
Definition 3.18. The polar set of `Q` is the height-one sublevel set of its extended-real
support function `ξ[Q]`. It consists of vectors whose inner product with every point of
`Q` is at most `1`. Taking `E = EuclideanSpace ℝ (Fin n)` recovers the textbook
`Qᵒ ⊆ ℝⁿ`. The based variant `polarSetAt Q xBar` takes the polar of the displacement
set from `xBar`.
-/
#check (@_root_.Set.polarSet :
  ∀ {E : Type u} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E], Set E → Set E)

#check (@_root_.Set.polarSet_eq_setOf_support_function_primal_le_one :
  ∀ {E : Type u} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] (Q : Set E),
    Set.polarSet Q = {g | ξ[Q] g ≤ (1 : EReal)})

#check (@_root_.Set.mem_polarSet_iff_forall_inner_left_le_one :
  ∀ {E : Type u} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Q : Set E} {g : E}, g ∈ Set.polarSet Q ↔ ∀ x ∈ Q, inner ℝ g x ≤ 1)

variable {E : Type u} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Membership in the polar set is the defining family of inequalities against `Q`. -/
theorem mem_polarSet_iff {Q : Set E} {g : E} :
    g ∈ Set.polarSet Q ↔ ∀ x ∈ Q, inner ℝ g x ≤ 1 :=
  Set.mem_polarSet_iff_forall_inner_left_le_one
