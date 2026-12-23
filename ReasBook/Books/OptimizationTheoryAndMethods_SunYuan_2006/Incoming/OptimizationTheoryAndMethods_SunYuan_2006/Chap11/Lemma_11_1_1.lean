/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter11.Lemma_11_1_1
import Mathlib.Tactic.Recall

noncomputable section
section Chapter11Lemma111
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

-- S-078-L58
recall _root_.feasiblePointArmijoHessianBound_isGreatest (f : E → ℝ) (xk d : E) (α : ℝ) {D : Set E}
    (hD : IsOpen D)
    (h_segment : segment ℝ xk (xk + (2 * α) • d) ⊆ D)
    (hC2 : ContDiffOn ℝ 2 f D) :
    IsGreatest ((fun t : ℝ ↦ ‖hessianAt f (xk + (t * α) • d)‖) '' Set.Icc (0 : ℝ) 2)
      (feasiblePointArmijoHessianBound f xk d α)

-- S-078-L69
recall _root_.feasiblePointArmijoHessianBound_hasHessianUpperBoundOn (f : E → ℝ) (xk d : E) (α : ℝ) {D : Set E}
    (hD : IsOpen D)
    (h_segment : segment ℝ xk (xk + (2 * α) • d) ⊆ D)
    (hC2 : ContDiffOn ℝ 2 f D) :
    HasHessianUpperBoundOn ((fun t : ℝ ↦ xk + (t * α) • d) '' Set.Icc (0 : ℝ) 2) f
      (feasiblePointArmijoHessianBound f xk d α)

-- S-078-L87
recall _root_.feasiblePointArmijoStep_decrease_of_double_mem (f : E → ℝ) (X : Set E) (c1 : ℝ) (xk d : E) (α : ℝ) {D : Set E}
    (hD : IsOpen D)
    (h_segment : segment ℝ xk (xk + (2 * α) • d) ⊆ D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hα : IsFeasiblePointArmijoStep f X xk d c1 α)
    (h_double_mem : xk + (2 * α) • d ∈ X) :
    f (xk + α • d) ≤
      f xk -
        (c1 * (1 - c1) / feasiblePointArmijoHessianBound f xk d α) *
          (inner ℝ d (gradient f xk) / ‖d‖) ^ (2 : ℕ)

-- S-078-L105
recall _root_.feasiblePointArmijoStep_decrease_of_double_not_mem (f : E → ℝ) (X : Set E) (c1 : ℝ) (xk d : E) (α : ℝ) {D : Set E}
    (hD : IsOpen D)
    (h_segment : segment ℝ xk (xk + (2 * α) • d) ⊆ D)
    (hC2 : ContDiffOn ℝ 2 f D)
    (hα : IsFeasiblePointArmijoStep f X xk d c1 α)
    (h_double_not_mem : xk + (2 * α) • d ∉ X) :
    f (xk + α • d) ≤
      f xk +
        c1 * (Metric.infDist xk Xᶜ / (2 * ‖d‖)) *
          inner ℝ d (gradient f xk)

end Chapter11Lemma111
end
