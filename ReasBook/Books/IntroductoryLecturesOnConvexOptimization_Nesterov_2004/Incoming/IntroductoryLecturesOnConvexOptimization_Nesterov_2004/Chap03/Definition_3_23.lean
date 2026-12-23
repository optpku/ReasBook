/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_22
import ReasLib.Analysis.Calculus.TangentCone.Polarity

open scoped NormalCone

universe u

/- Source-facing Lean notation for the textbook tangent-cone family `T_Q`. -/
namespace TangentCone

scoped notation:max "𝒯[" Q "]" => posTangentConeAt Q

end TangentCone

open scoped TangentCone

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Definition_3_23.lean
Definition 3.23 gives the polarity criterion for the textbook tangent cone `𝒯[Q] xBar`.
At a point `xBar ∈ Q` of a convex set, a direction `p` is tangent exactly when
`inner ℝ g p` is nonnegative for every normal vector `g ∈ N[Q] xBar`. The textbook
closed convex case in `ℝⁿ` specializes the complete real inner-product-space statement,
which needs only convexity and feasibility of the base point. -/
#check (_root_.mem_tangentCone_iff :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Q : Set E} {xBar p : E},
    Convex ℝ Q → xBar ∈ Q → (p ∈ 𝒯[Q] xBar ↔ ∀ g ∈ N[Q] xBar, 0 ≤ inner ℝ g p))
