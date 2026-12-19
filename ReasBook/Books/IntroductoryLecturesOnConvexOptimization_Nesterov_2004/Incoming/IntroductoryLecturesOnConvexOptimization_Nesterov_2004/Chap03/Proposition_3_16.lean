/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_5
import ReasLib.Analysis.Convex.Subdifferential.WithTopNorm

open scoped WithTopConvexAnalysis

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/- Membership in the norm subdifferential is exactly the affine lower-support inequality for the
norm. -/
#check (@_root_.mem_subdifferential_coe_real_iff E _ _ (fun y : E ↦ ‖y‖) :
  ∀ {x g : E},
    g ∈ ∂ (fun y : E ↦ (‖y‖ : WithTop ℝ))(x) ↔ ∀ y : E, ‖x‖ + inner ℝ g (y - x) ≤ ‖y‖)

#check (@_root_.WithTopConvexAnalysis.subdifferential_norm_zero_eq_closedBall :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    ∂ (fun y : E ↦ (‖y‖ : WithTop ℝ))(0) = Metric.closedBall 0 1)

#check (@_root_.WithTopConvexAnalysis.subdifferential_norm_eq_singleton_of_ne_zero :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : E), x ≠ 0 →
    ∂ (fun y : E ↦ (‖y‖ : WithTop ℝ))(x) = {‖x‖⁻¹ • x})

open scoped Classical in
/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Proposition_3_16.lean
Proposition 3.16 describes the vector subdifferential of the norm. The statement works
intrinsically in a real inner-product space, including the Euclidean specialization. At the
origin the subdifferential is the closed unit ball, and at a nonzero vector it consists of
that vector normalized to unit length. -/
#check (@_root_.WithTopConvexAnalysis.subdifferential_norm_eq_piecewise :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : E),
    ∂ (fun y : E ↦ (‖y‖ : WithTop ℝ))(x) =
      if x = 0 then Metric.closedBall 0 1 else {‖x‖⁻¹ • x})
