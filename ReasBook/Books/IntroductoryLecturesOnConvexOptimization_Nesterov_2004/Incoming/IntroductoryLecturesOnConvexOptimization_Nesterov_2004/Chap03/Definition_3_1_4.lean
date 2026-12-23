/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_4_1

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Definition_3_1_4.lean
Definition 3.1.4 concerns affine hyperplanes, supporting hyperplanes, and separation of a point
from a set in a real inner-product space. Specializing `E = EuclideanSpace ℝ (Fin n)` recovers
the textbook setting `ℝⁿ`.

`ReasLib.Analysis.InnerProductSpace.OrientedHyperplane` defines `AffineHyperplane` by a chosen
nonzero normal and a real offset. It provides bundled predicates for support and weak and
strict separation. The coordinate carrier is the level set `nesterovHyperplane g γ`.
The coordinate predicates are `IsSupportingHyperplane`, `SeparatesPointFromWith`, and
`StrictlySeparatesPointFromWith`. Mathlib's related `Set.IsExposed` describes the subset
where a functional attains its maximum.

The checks below cover the bundled and coordinate forms of the textbook definitions.
The two-set separation entry is in `Definition_3_12.lean`.
-/
#check (@_root_.AffineHyperplane :
  (E : Type u) → [SeminormedAddCommGroup E] → [InnerProductSpace ℝ E] → Type u)

variable {E : Type u} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

#check (_root_.AffineHyperplane.IsSupporting : AffineHyperplane E → Set E → Prop)
#check (_root_.AffineHyperplane.SeparatesPointFrom : AffineHyperplane E → Set E → E → Prop)
#check (_root_.AffineHyperplane.StrictlySeparatesPointFrom : AffineHyperplane E → Set E → E → Prop)
#check (_root_.nesterovHyperplane : E → ℝ → Set E)
#check (_root_.IsSupportingHyperplane : Set E → E → ℝ → Prop)
#check (_root_.SeparatesPointFromWith : Set E → E → E → ℝ → Prop)
#check (_root_.StrictlySeparatesPointFromWith : Set E → E → E → ℝ → Prop)
