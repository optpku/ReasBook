/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_0_13

universe u

open scoped DikinEllipsoidNotation

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

variable (f : E → ℝ) (x : E) (Mf : NNReal)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Definition_5_0_14.lean
Definition 5.0.14 uses the open Dikin ellipsoid of `f` at `x` with radius `1 / M_f`,
where `M_f` is the nonnegative self-concordance parameter. The neighborhood
`W⁰[f; x](1 / M_f)` consists of displacements with Hessian local norm strictly below that radius,
as in `ConvexAnalysis.openDikinEllipsoid`. -/
#check (_root_.ConvexAnalysis.openDikinEllipsoid f x (1 / (Mf : ℝ)) : Set E)

variable {f x Mf}

/-- If the Hessian quadratic form of `y - x` at `x` is nonnegative, then `y` belongs to the open
Dikin ellipsoid of radius `1 / Mf` if and only if that quadratic form is strictly less than
`1 / Mf ^ 2`. -/
theorem mem_openDikinEllipsoid_inv_constant_iff_hessian_quadratic_lt_inv_sq
    (f : E → ℝ) (x y : E) (Mf : NNReal)
    (hquad_nonneg : 0 ≤ inner ℝ (y - x) (hessian f x (y - x))) :
    y ∈ W⁰[f; x](1 / (Mf : ℝ)) ↔
      inner ℝ (y - x) (hessian f x (y - x)) < 1 / (Mf : ℝ) ^ (2 : ℕ) := by
  simpa [one_div] using
    (ConvexAnalysis.mem_openDikinEllipsoid_iff_hessian_quadratic_lt_sq
      f x y hquad_nonneg (by positivity : 0 ≤ 1 / (Mf : ℝ)))
