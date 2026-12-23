/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Analysis.Convex.FirstOrder
import ReasLib.Analysis.Convex.StrongConvex

open scoped Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section

variable {h : E → ℝ} (hConv : ConvexOn ℝ Set.univ h) {x y : E} {h' : E →L[ℝ] ℝ}
  (hx : HasFDerivAt h h' x)

/- The affine tangent at a differentiability point of a convex function on the whole
space gives a lower bound at every point. -/
#check (_root_.ConvexOn.firstOrder_of_hasFDerivAt hConv hx (Set.mem_univ x) (Set.mem_univ y) :
  h x + h' (y - x) ≤ h y)

end

variable [CompleteSpace E]

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap05/Lemma_5_7_5.lean
The coordinate-free form of the source's ℝⁿ result uses strong convexity, a global
minimizer, and differentiability at the evaluation point. -/
#check (_root_.StrongConvexOn.sub_globalMin_le_inv_mul_norm_gradient_sq :
  ∀ (f : E → ℝ) (m : ℝ) (x xStar : E), 0 < m →
    StrongConvexOn Set.univ m f → DifferentiableAt ℝ f x → IsMinOn f Set.univ xStar →
      f x - f xStar ≤ (1 / m) * ‖∇ f x‖ ^ (2 : ℕ))
