/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_1_1

import ReasLib.Analysis.Convex.SelfConcordance.Loewner

open scoped Gradient HessianLocalNorm

noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {dom : Set E} {Mf : NNReal} {f : E → ℝ}

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Corollary_5_1_1.lean
For a convex `C³` function on an open domain, self-concordance with constant `Mf` is equivalent
to an upper Loewner bound on the directional derivative of the Hessian. The sharp mixed cubic
bound supplies the quadratic-form inequality. Testing the operator bound in the directions
`u` and `-u` recovers the absolute diagonal cubic bound. The legacy statements below use the
equivalent line-derivative formulation from Definition 5.1.1. -/
#check (@_root_.ConvexAnalysis.isSelfConcordantOnWith_iff_fderiv_hessian_le :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {dom : Set E} {Mf : NNReal} {f : E → ℝ},
    IsOpen dom → ContDiffOn ℝ 3 f dom → ConvexOn ℝ dom f →
    (ConvexAnalysis.IsSelfConcordantOnWith dom Mf f ↔
      ∀ ⦃x : E⦄ (_hx : x ∈ dom) (u : E),
        fderiv ℝ (hessian f) x u ≤
          (2 * (Mf : ℝ) * ‖u‖[f; x]) • hessian f x))

namespace IsSelfConcordantOnWith

/-- Corollary 5.1.1, forward direction: the Chapter 5 owner `IsSelfConcordantOnWith dom Mf f`
implies the Hessian-direction operator inequality
`D³f(x)[u] ≤ 2 M_f ‖u‖_{∇² f(x)} ∇² f(x)` on `dom`. -/
theorem thirdDerivative_operator_le
    (hself : IsSelfConcordantOnWith dom Mf f) {x : E} (hx : x ∈ dom) (u : E) :
    fderiv ℝ (hessian f) x u ≤
      (2 * (Mf : ℝ) * ‖u‖[f; x]) • hessian f x := by
  exact (iff_canonical.mp hself).fderiv_hessian_le hx u

/-- Corollary 5.1.1, converse direction: under the standing open-domain, `C³`, and convexity
assumptions, the Hessian-direction operator inequality reconstructs
`IsSelfConcordantOnWith dom Mf f`. -/
theorem of_thirdDerivative_operator_le
    (h_open : IsOpen dom) (h_contDiff : ContDiffOn ℝ 3 f dom) (h_convexOn : ConvexOn ℝ dom f)
    (hoperator : ∀ ⦃x : E⦄ (_hx : x ∈ dom) (u : E),
      fderiv ℝ (hessian f) x u ≤
        (2 * (Mf : ℝ) * ‖u‖[f; x]) • hessian f x) :
    IsSelfConcordantOnWith dom Mf f := by
  exact iff_canonical.mpr
    (ConvexAnalysis.IsSelfConcordantOnWith.of_fderiv_hessian_le
      h_open h_contDiff h_convexOn hoperator)

end IsSelfConcordantOnWith

/-- Corollary 5 1 1: for a thrice continuously differentiable convex function on an open convex
domain, the quantitative self-concordance owner `IsSelfConcordantOnWith dom Mf f` is equivalent
to the Loewner-order bound `D³f(x)[u] ≤ 2 M_f ‖u‖_{∇² f(x)} ∇² f(x)` on the directional
derivative of the Hessian. -/
theorem selfConcordant_iff_thirdDerivative_operator_le
    (h_open : IsOpen dom) (h_contDiff : ContDiffOn ℝ 3 f dom) (h_convexOn : ConvexOn ℝ dom f) :
    IsSelfConcordantOnWith dom Mf f ↔
      ∀ ⦃x : E⦄ (_hx : x ∈ dom) (u : E),
        fderiv ℝ (hessian f) x u ≤
          (2 * (Mf : ℝ) * ‖u‖[f; x]) • hessian f x := by
  exact IsSelfConcordantOnWith.iff_canonical.trans
    (ConvexAnalysis.isSelfConcordantOnWith_iff_fderiv_hessian_le h_open h_contDiff h_convexOn)

end
