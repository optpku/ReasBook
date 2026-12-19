/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Remark_3_1_2_3
import ReasLib.Analysis.Convex.Perspective

universe u

/-
The perspective homogenization of an unconstrained objective `φ : E → ℝ` has formula
`(τ, y) ↦ τ * φ (τ⁻¹ • y)` for `τ > 0`. Its natural cone consists of the pairs with
positive first coordinate together with the origin. The perspective is positively homogeneous
of degree one on that cone.

The unit slice `{z : ℝ × E | z.1 = 1}` recovers the original objective at `(1, y)`.
Minimization on this slice is equivalent to whole-space minimization of `φ`, expressed by
`IsMinOn φ Set.univ y`.
-/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Definition_7_5.lean
Definition 7.5: the homogenized objective of `φ` is the existing perspective transform on
`ℝ × E`, with its natural cone domain `perspectiveCone E`. -/
#check (_root_.perspectiveTransform :
  ∀ {E : Type u} [AddCommMonoid E] [Module ℝ E], (E → ℝ) → ℝ × E → ℝ)

#check (_root_.perspectiveCone :
  ∀ (E : Type u) [AddCommMonoid E] [Module ℝ E], ConvexCone ℝ (ℝ × E))

#check (_root_.perspectiveTransform_isPositivelyHomogeneousOn :
  ∀ {E : Type u} [AddCommMonoid E] [Module ℝ E] {f : E → ℝ},
    IsPositivelyHomogeneousOn 1 (perspectiveCone E) (perspectiveTransform f))

#check (_root_.perspectiveTransform_apply_one :
  ∀ {E : Type u} [AddCommMonoid E] [Module ℝ E] (φ : E → ℝ) (y : E),
    perspectiveTransform φ (1, y) = φ y)

#check (_root_.isMinOn_univ_iff_isMinOn_perspectiveTransform_unitSlice :
  ∀ {E : Type u} [AddCommMonoid E] [Module ℝ E] {φ : E → ℝ} {y : E},
    IsMinOn φ Set.univ y ↔
      IsMinOn (perspectiveTransform φ) {z : ℝ × E | z.1 = 1} (1, y))
