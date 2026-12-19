/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Lemma_3_1_18
import ReasLib.Analysis.Convex.NormalCone.Inward

universe u

/- In real inner-product-space convex analysis, the textbook normal cone at `xBar` is the
inner dual of the displacement set `Q - xBar`. The defining object needs no closedness,
convexity, or membership assumption `xBar ∈ Q`. The sign-reversal law gives the inequality
used in downstream results such as `level_set_inequality_at_iff`. -/

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Definition_3_22.lean
Definition 3.22. The normal cone to `Q` at `xBar` is the inner dual of `Q - xBar`. -/
#check (_root_.inwardNormalCone : Set V → V → ProperCone ℝ V)

#check (_root_.mem_inwardNormalCone_iff : ∀ {Q : Set V} {xBar g : V},
  g ∈ inwardNormalCone Q xBar ↔ ∀ x ∈ Q, 0 ≤ inner ℝ g (x - xBar))

#check (_root_.neg_mem_inwardNormalCone_iff : ∀ {Q : Set V} {xBar g : V},
  -g ∈ inwardNormalCone Q xBar ↔ ∀ x ∈ Q, inner ℝ g (xBar - x) ≥ 0)

/- Source-facing Lean notation for the textbook normal-cone family `N_Q`. -/
namespace NormalCone

scoped notation:max "N[" Q "]" => inwardNormalCone Q

end NormalCone

open scoped NormalCone

/-- Membership in the normal cone is exactly the defining supporting-halfspace inequality against
every point of `Q`. -/
theorem mem_normalCone_iff {Q : Set V} {xBar g : V} :
    g ∈ N[Q] xBar ↔ ∀ x ∈ Q, 0 ≤ inner ℝ g (x - xBar) :=
  mem_inwardNormalCone_iff

/-- Rewriting the normal-cone condition for `-g` gives the textbook inequality
`⟪g, xBar - x⟫ ≥ 0`. -/
theorem neg_mem_normalCone_iff {Q : Set V} {xBar g : V} :
    -g ∈ N[Q] xBar ↔ ∀ x ∈ Q, inner ℝ g (xBar - x) ≥ 0 :=
  neg_mem_inwardNormalCone_iff
