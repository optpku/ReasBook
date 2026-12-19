/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_0_7

import ReasLib.Analysis.Convex.StrongConvexity.LipschitzHessian
import ReasLib.Analysis.Convex.SelfConcordance

open scoped Gradient StrongConvexC22

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Definition_5_2_8.lean
Definition 5.2.8: a real-valued objective belongs to `𝓢[σ₂, L₃]²²` when it is
three-times continuously differentiable, `σ₂`-strongly convex on the whole space with
`σ₂ > 0`, and belongs to the Hessian-Lipschitz class `C22[L₃]`. The Hessian regularity
is inherited from that class. The projections supply positivity, strong convexity, and
`C³` regularity, and the real Hilbert space estimate follows from the inherited Lipschitz
bound. For positive `σ₂`, the self-concordance coefficient is `L₃ / (2 σ₂ √σ₂)`. -/
#check (@_root_.ConvexAnalysis.IsStrongConvexC3Objective :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E], ℝ → NNReal → (E → ℝ) → Prop)

#check (@_root_.ConvexAnalysis.IsStrongConvexC3Objective.mem_iff :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σ2 : ℝ} {L3 : NNReal} {f : E → ℝ},
    f ∈ 𝓢[σ2, L3]²² ↔ ConvexAnalysis.IsStrongConvexC3Objective σ2 L3 f)

#check (@_root_.ConvexAnalysis.IsStrongConvexC3Objective.mem_C22 :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σ2 : ℝ} {L3 : NNReal} {f : E → ℝ} (_ : f ∈ 𝓢[σ2, L3]²²),
    f ∈ C22[L3])

#check (@_root_.ConvexAnalysis.IsStrongConvexC3Objective.hessian_norm_sub_le :
  ∀ {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {σ2 : ℝ} {L3 : NNReal} {f : X → ℝ} (_ : f ∈ 𝓢[σ2, L3]²²) (x y : X),
    ‖hessian f x - hessian f y‖ ≤ (L3 : ℝ) * ‖x - y‖)

#check (_root_.strongConvexSelfConcordanceConstant : ℝ → NNReal → NNReal)

#check (@_root_.coe_strongConvexSelfConcordanceConstant :
  ∀ {σ2 : ℝ} {L3 : NNReal}, 0 < σ2 →
    (strongConvexSelfConcordanceConstant σ2 L3 : ℝ) = (L3 : ℝ) / (2 * σ2 * Real.sqrt σ2))

#check (@_root_.two_mul_coe_strongConvexSelfConcordanceConstant :
  ∀ {σ2 : ℝ} {L3 : NNReal}, 0 < σ2 →
    2 * (strongConvexSelfConcordanceConstant σ2 L3 : ℝ) = (L3 : ℝ) / (σ2 * Real.sqrt σ2))
