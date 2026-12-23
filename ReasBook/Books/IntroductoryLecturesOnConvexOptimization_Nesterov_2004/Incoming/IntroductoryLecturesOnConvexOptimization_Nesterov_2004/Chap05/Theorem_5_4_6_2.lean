/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_4_16
import ReasLib.Analysis.Convex.BetaCompatibility

universe u v

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Theorem_5_4_6_2.lean
Theorem 5.4.6.2. A positive linear combination of two β-compatible maps with the same
domain, cone, and self-concordant barrier is β-compatible with those same parameters. -/
#check (_root_.ConvexAnalysis.IsBetaCompatibleWith.pos_combination :
  ∀ {E₁ : Type u} {E₂ : Type v}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {Q₁ : Set E₁} {K : ConvexCone ℝ E₂} {F : E₁ → ℝ} {β : NNReal}
    {ξ₁ ξ₂ : E₁ → E₂} {α₁ α₂ : ℝ},
    ConvexAnalysis.IsBetaCompatibleWith Q₁ K F β ξ₁ →
    ConvexAnalysis.IsBetaCompatibleWith Q₁ K F β ξ₂ →
    0 < α₁ → 0 < α₂ →
    ConvexAnalysis.IsBetaCompatibleWith Q₁ K F β (α₁ • ξ₁ + α₂ • ξ₂))
